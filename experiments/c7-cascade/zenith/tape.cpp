// Optional floating-point search kernel. The certificate uses Python only.
#include <algorithm>
#include <cstring>

// Rows and sparse matrix entries match the NumPy arrays in Model.build.
struct Row { int op, z, a, b; };
struct Term { int i, j; double coef; };
static_assert(sizeof(int) == 4 && sizeof(Row) == 16 && sizeof(Term) == 16);

constexpr int width = 81;
enum Operation {
    Add = 1, Multiply, VectorAdd, VectorMultiply, Scale, First, Second, Sparse
};

// Reverse mode accumulates the transpose derivative into g, using values
// from the forward pass. For a sparse map the entries are [b, op - Sparse).
extern "C" void exec_tape(int n, const Row *rows, const Term *terms,
                          double *w, double *g, int reverse) {
    for (int u = 0; u < n; ++u) {
        auto [op, z, a, b] = rows[reverse ? n - 1 - u : u];
        if (!reverse) {
            switch (op) {
            case Add: w[z] = w[a] + w[b]; break;
            case Multiply: w[z] = w[a] * w[b]; break;
            case VectorAdd:
                for (int j = 0; j < width; ++j) w[z+j] = w[a+j] + w[b+j];
                break;
            case VectorMultiply:
                for (int j = 0; j < width; ++j) w[z+j] = w[a+j] * w[b+j];
                break;
            case Scale:
                for (int j = 0; j < width; ++j) w[z+j] = w[a+j] * w[b];
                break;
            case First: w[z] = w[a] - (w[a+54] - w[a+27]) * .5; break;
            case Second: w[z] = (w[a+54] - w[a+27]) * .5; break;
            default:
                std::fill_n(w+z, width, 0.);
                for (int k = b; k < op - Sparse; ++k) {
                    auto [i, j, coef] = terms[k];
                    w[z+i] += coef * w[a+j];
                }
            }
            continue;
        }

        switch (op) {
        case Add:
            g[a] += g[z];
            g[b] += g[z];
            break;
        case Multiply:
            g[a] += g[z] * w[b];
            g[b] += g[z] * w[a];
            break;
        case VectorAdd:
            for (int j = 0; j < width; ++j) {
                g[a+j] += g[z+j];
                g[b+j] += g[z+j];
            }
            break;
        case VectorMultiply:
            for (int j = 0; j < width; ++j) {
                g[a+j] += g[z+j] * w[b+j];
                g[b+j] += g[z+j] * w[a+j];
            }
            break;
        case Scale: {
            double h = 0.;
            for (int j = 0; j < width; ++j) {
                g[a+j] += g[z+j] * w[b];
                h += g[z+j] * w[a+j];
            }
            g[b] += h;
            break;
        }
        case First:
        case Second: {
            if (op == First) g[a] += g[z];
            double h = g[z] * (op == First ? -.5 : .5);
            g[a+54] += h;
            g[a+27] -= h;
            break;
        }
        default:
            for (int k = b; k < op - Sparse; ++k) {
                auto [i, j, coef] = terms[k];
                g[a+j] += coef * g[z+i];
            }
        }
    }
}

// A negative index requests the highest-scoring option of this width.
// A fixed index simply replays the earlier choice.
extern "C" void pick(int n, const int *spec, const double *w, const int *outputs,
                     const double *sens, int *chosen, double *next) {
    for (int i = 0; i < n; ++i) {
        int k = chosen[i];
        if (k < 0) {
            int start = spec[2*i], end = spec[2*i+1];
            k = start;
            double best = -1.e300;
            for (int j = start; j < end; ++j) {
                double t = 0.;
                auto x = w + outputs[j];
                for (int l = 0; l < width; ++l) t += sens[i*width+l] * x[l];
                if (t > best) {
                    k = j;
                    best = t;
                }
            }
            chosen[i] = k;
        }
        std::memcpy(next+i*width, w+outputs[k], width*sizeof(double));
    }
}
