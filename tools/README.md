# Proof tools

Start with the question you want to answer. Run commands from the repository
root after [preparing the pinned tools](../mathematics/README.md#run-the-checks).

| Question | Where to start |
| --- | --- |
| Can Lean use a saved Omega proof? | [Compare both Cantor translations](correspondence/#compare-saved-bodies-with-source) |
| Can Omega check a proof written in Lean? | [Extract an elaborated proof](correspondence/#try-both-directions) |
| Did a shorter proof move work into a dependency? | [Count compiled declarations, terms and axioms](dependencies/) |
| Does a compiler revision reject a false statement? | [Test valid and damaged declarations together](qualification/) |
| Can Omega generate negative tests for real proofs? | [Mutate one proof step at a time](qualification/mutations/) |
| Can Omega assemble a proof from pinned excerpts? | [Read and check source lines](lines/) |

For one registered theorem, [find its sources](../verification/#find-a-proof).
The [receiver](../receiver/) owns the independent certificate checks.
Arguments specific to one conjecture live beside [that proof](../landmarks/).
