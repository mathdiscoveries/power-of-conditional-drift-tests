"""Check cancellation, repeat probabilities and the power plot."""
from fractions import Fraction
from itertools import product
from math import erfc, sqrt
from statistics import NormalDist

from ouropen_emit import Emitter


def check_power_plot(report):
    normal = NormalDist()
    level = 0.05
    z = normal.inv_cdf(level)
    grid = [4 * i / 300 for i in range(301)]
    dense = [normal.cdf(z + x) for x in grid]
    sparse = [normal.cdf(z + max(x - 1, 0)) for x in grid]
    for name, values, cost in [('dense', dense, 0), ('sparse', sparse, 1)]:
        target = [0.5 * erfc((-z - max(x - cost, 0)) / sqrt(2))
                  for x in grid]
        errors = [abs(y - t) for y, t in zip(values, target)]
        report.check(name + '_grid', max(errors) < 1e-14,
                     '301 points over [0,4], level 0.05, tolerance 1')
        report.check(name + '_increasing', values == sorted(values))
        for x in range(5):
            report.emit(name + str(x), round(values[75 * x], 10),
                        auxiliary=True, note=f'Power at signal slope {x}')
    report.check('flat_below_cost',
                 all(abs(y - level) < 1e-14 for y in sparse[:76]))
    report.check('unit_shift', all(abs(y - t) < 1e-14
                                   for y, t in zip(sparse[75:], dense)))


def main():
    report = Emitter()
    for memory in range(1, 5):
        for lag in range(1, memory + 2):
            signs = product((-1, 1), repeat=memory + lag)
            hits = sum(x[:memory] == x[lag:] for x in signs)
            report.check(f'word_{memory}_{lag}', hits == 2 ** lag)
    for radius in range(1, 6):
        drift = Fraction(1, 2)
        weight = drift / (radius + drift)
        report.check(f'cancel_{radius}',
                     (1 - weight) * drift == weight * radius)
    check_power_plot(report)
    report.save()


if __name__ == '__main__':
    main()
