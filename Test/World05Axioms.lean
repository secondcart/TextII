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
#print axioms TextII.peirce
#print axioms TextII.doubleNeg
#print axioms TextII.decidableExcludedMiddle
#print axioms TextII.impAsOr
#print axioms TextII.deMorganAnd
#print axioms TextII.deMorganOr

-- 第1問の補足。二つの原理が互いに導けることを、古典論理を追加せずに示す。
theorem TextII.peirce_iff_em :
    (∀ P Q : Prop, ((P → Q) → P) → P) ↔ (∀ P : Prop, P ∨ ¬ P) := by
  constructor
  · intro law P
    -- パースの法則で、結論に排中律そのものを選ぶ。
    apply law (P ∨ ¬ P) False
    intro hn
    right
    intro hp
    apply hn
    left
    exact hp
  · intro em P Q h
    -- 第1問の by_cases で使った原理を、ここでは仮定 em から取り出す。
    rcases em P with hp | hnp
    · exact hp
    · apply h
      intro hp
      exact False.elim (hnp hp)

#print axioms TextII.peirce_iff_em
