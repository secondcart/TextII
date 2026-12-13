import Game.Topics.Inference

/-! 第5ワールド補足：ゲーム外で真理値の計算と公理依存を確認する。
`#eval` と `#print axioms` はタクティクではなくコマンド。
実行: lake env lean Test/World05Axioms.lean
注意：`Decidable P` は決定可能性を仮定する型で、具体的な計算手順とは限らない。
-/

#eval TextII.implicationBool true true
#eval TextII.implicationBool true false
#eval TextII.implicationBool false true
#eval TextII.implicationBool false false

#print axioms TextII.modusPonens
#print axioms TextII.modusTollens
#print axioms TextII.excludedMiddle
#print axioms TextII.doubleNeg
#print axioms TextII.decidableExcludedMiddle
#print axioms TextII.impAsOr
#print axioms TextII.deMorganAnd
#print axioms TextII.deMorganOr
