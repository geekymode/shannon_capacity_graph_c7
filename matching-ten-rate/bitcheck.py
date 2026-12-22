"""Index the right-hand words by coordinate and label, preserving directed tests."""
def separated(left, right, edges, internal=False):
    n = len(right)
    positions = [{} for _ in edges]
    for j, word in enumerate(right):
        for col, letter in zip(positions, word, strict=True):
            col[letter] = col.get(letter, 0) | (1 << j)
    masks = []
    for col, relation in zip(positions, edges, strict=True):
        row = {}
        for x, y in relation:
            row[x] = row.get(x, 0) | col.get(y, 0)
        masks.append(row)
    all_bits = (1 << n) - 1
    for i, word in enumerate(left):
        # combinations(rows, 2) compares i with j strictly greater than i.
        required = all_bits if not internal else all_bits ^ ((1 << (i+1)) - 1)
        covered = 0
        for index, letter in zip(masks, word, strict=True):
            covered |= index.get(letter, 0)
        if covered & required != required:
            return False
    return True
