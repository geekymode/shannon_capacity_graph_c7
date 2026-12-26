"""Hold depth fixed and compare the new construction with two controls."""
from check import prev, setup, weight, NUM, SCALE, SHORT


def control():
    old = prev.load()
    assert prev.weight(old, prev.NUM) > prev.SCALE
    old = (*old[:4], 85, old[-1])
    assert prev.weight(old, prev.NUM) > prev.SCALE
    assert prev.weight(old, prev.NUM + 1, upper=True) < prev.SCALE
    print("Previous schedule extended to 85 rounds still brackets at", prev.RATE)
    new = setup()
    at_old = weight(new, prev.NUM) - SCALE
    print("New surplus at the previous cutoff at least", at_old, "/", SCALE)
    assert at_old > 0
    # Before exchanging the VV and VJ public assignments.
    from unittest.mock import patch

    initial = [
        [6 if word == "VV" else 5 if word == "VJ" else u, word] for u, word in SHORT
    ]
    with patch("check.SHORT", initial):
        original = setup()
        high = weight(original, NUM, upper=True) - SCALE
        print(
            "Without width-one exchange at the new cutoff, surplus at most",
            high,
            "/",
            SCALE,
        )
        assert high < 0


if __name__ == "__main__":
    control()
