# Residual games and Lean certificate checking

These modules use Lean's standard distribution. The toolchain is pinned in [lean-toolchain](lean-toolchain). The namespace `Contacts` is shared by the finite contact games and the [infinite-plane proof](../braid/README.md).

## What is proved

A target is a natural number whose set bits index the cells Black still needs. White deletes each target it meets. Zero is a completed Black target, while the empty list is a win for White.

* [Game.lean](Game.lean) defines `Hold` for a finite horizon, `Safe` for all horizons and `Refines` for target containment. A move on a cell outside the support has no effect. The theorem `uniform_reply` uses the finiteness of the live replies, together with one representative of the passes, to obtain a single safe reply at every safe position.
* [Guard.lean](Guard.lean) proves the domination rule by swapping two cell labels. It also proves that a fresh, disjoint protective pair may be added to a safe game.
* [Packet.lean](Packet.lean) decodes integers and reconstructs residual targets from bit masks. The encoded data are arbitrary inputs to the soundness proofs.
* [Patch.lean](Patch.lean) checks that every current target contains a target of a previously verified game or an added pair. Every new pair needs two distinct unused cells. A pair can cover several targets.
* [White.lean](White.lean) checks a decision graph in postorder. A row gives finitely many Black moves with White replies. Every omitted Black move must be dominated by a checked move. All table references resolve to games already proved safe, with an empty game as fallback. The final target check is against the game in the theorem.

The resulting theorem is `Contacts.White.check_sound : White.check d g = true → Safe g`. It holds for every byte array `d` and game `g`. No property of a search program, compressor or log is a premise.

## Replaying a proof

Use the driver for the chosen result. The [plane driver](../braid/lean/verify.py) runs from a fresh directory and invokes Lean serially. [native.py](native.py) compiles the Lean checker with the pinned toolchain for the large evaluations. [compress.cpp](compress.cpp) is a separate C++17 data producer. Only its output bytes reach the checker.

The final aggregation uses Lean’s module setup format to load just the public `.olean` and `.ir.sig` of each checked leaf. This keeps the private input packets out of memory during aggregation. All proof modules are first compiled separately, with their concrete packets.

The mathematical soundness lemmas use the standard Lean axioms. For a large concrete packet the drivers use `native_decide`, so those evaluations additionally trust Lean's native code generation and runtime. Each driver prints the dependencies with `#print axioms` and aborts on a Lean error or `sorryAx`.
