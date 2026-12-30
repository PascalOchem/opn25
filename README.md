# Odd perfect numbers in 23 states

A 23-state binary Turing machine starts in state A on a two-sided tape filled with zeros. **It halts if and only if an odd perfect number exists.** The proof establishes this equivalence. Whether the machine halts remains open.

- [Transition table and proof outline (PDF)](OPN23.pdf)
- [Self-contained Lean proof](OPN23.lean)
- [Machine in bbchallenge notation](OPN23.txt)

## Verify the proof

With Lean 4.19.0, run the following command from the repository root.

```sh
lean OPN23.lean
```

The file imports only `Std`. The theorem `OPN23.table_code` checks the machine string, and `OPN23.halts_zero_tape_iff` proves both directions of the equivalence.

## How it works

The machine reaches its first candidate, 3, after 58 transitions. It tests successive odd integers. For each candidate, it subtracts the positive proper divisors in increasing order from a budget equal to the candidate. It then tries to subtract the candidate itself.

The machine halts exactly when the budget first runs out just before that last subtraction. If the budget reaches zero while a proper divisor remains, the machine advances to the next odd integer. The proof covers this case without assuming it never occurs.
