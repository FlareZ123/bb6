#!/usr/bin/env python3
"""Regenerate the twenty newly classified E1 cylinders, without repeating the
eighteen-child exact witness job. The source checker establishes every leaf."""
import os
from prepare_e1_child import prepare
EXTRA = [["0RE","0LF"],["1RE","0LA"],["1RE","0LB"],["1RE","0LC"],["1RE","0LD"],["1RE","0LF"],["1RE","0RB"],["1RE","0RC"],["1RE","0RD"],["1RE","0RE"],["1RE","0RF"],["1RE","1LB"],["1RE","1LC"],["1RE","1LD"],["1RE","1LE"],["1RE","1LF"],["1RE","1RB"],["1RE","1RC"],["1RE","1RE"],["1RE","1RF"]]
if __name__ == '__main__':
    os.environ.setdefault('RAW40_MAX_REC_DEPTH','1000000')
    for family,child in EXTRA:
        prepare(family,child)
