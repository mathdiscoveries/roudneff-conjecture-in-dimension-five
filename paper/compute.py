"""Count projective complete words independently of the binomial formula."""

from itertools import product
from math import comb

from ouropen_emit import Emitter


def complete_words(d, n):
    def tope(word):
        return sum(a != b for a, b in zip(word, word[1:])) <= d

    for tail in product((-1, 1), repeat=n - 1):
        word = (1,) + tail
        if tope(word) and all(
                tope(word[:i] + (-s,) + word[i + 1:])
                for i, s in enumerate(word)):
            yield word


def main():
    out = Emitter()
    d = 5
    for key, n in zip(('nine', 'ten', 'eleven'), range(2 * d - 1, 2 * d + 2)):
        count = sum(1 for _ in complete_words(d, n))
        low = sum(comb(n - 1, i) for i in range(d - 1))
        extra = comb(d, n - d) + comb(d - 1, n - d - 1)
        out.check('formula_' + key, count == low + extra)
        out.emit(key, count, note='Complete cyclic cells on ' + str(n) +
                 ' elements in dimension five')
    out.save()


if __name__ == '__main__':
    main()
