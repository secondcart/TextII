import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 23
Title "発展：相異なる三元の冪集合の要素数"

Introduction "具体的な Letter から任意の型 α へ一般化します。等号が決定可能で、a,b,c が相異なるという仮定を使います。今回は三元集合の要素数に関する Mathlib の定理を利用します。"

/-- 発展：相異なる三元の冪集合の要素数。表示された命題を証明してください。 -/
Statement {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).powerset.card = 8 := by
  Hint (strict := true) "三つの非等号を連言に組み立て、 で元の有限集合の要素数が 3 だと示します。"
  Hint (hidden := true) "三つの非等号を連言に組み立て、`Finset.card_triple_eq_three_iff.mpr` で元の有限集合の要素数が 3 だと示します。"
  have hcard : ({a, b, c} : Finset α).card = 3 := Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  Hint "冪集合の要素数の公式と hcard を使い、2^3 = 8 を計算します。"
  Hint (hidden := true) "入力例：`norm_num [TextII.powersetCard, hcard]`。変数名は画面に合わせてください。"
  norm_num [TextII.powersetCard, hcard]

NewTheorem Finset.card_triple_eq_three_iff

Conclusion "相異なるという仮定が重要です。三つの元が全て同じなら部分集合は二つになります。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 Lean：`have hcard : ({a, b, c} : Finset α).card = 3 := Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩`\n2. 具体的な数値を計算する。 冪集合の要素数の公式と hcard を使い、2^3 = 8 を計算します。 Lean：`norm_num [TextII.powersetCard, hcard]`"
