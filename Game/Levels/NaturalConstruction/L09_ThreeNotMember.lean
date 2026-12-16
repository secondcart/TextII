import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 9
Title "3 は0、1、2のどれでもない"

Introduction "
0、1、2 は3に属します。3 がそのいずれかなら自己所属が生じます。正則性公理の帰結を仮定します。
"

/-- 3 は0、1、2のどれでもない。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : TextII.threeOf z s ∉ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  Hint (strict := true) "3 が三元集合に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "三元集合への所属を等号の選言に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at {h}`"
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  Hint (strict := true) "自己所属を示せば矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hNo} (TextII.threeOf {z} {s})`"
  apply hNo (TextII.threeOf z s)
  Hint (strict := true) "3 の所属条件を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.memThree {E} {z} {s} {hz} {hs} (TextII.threeOf {z} {s})).mpr`"
  apply (TextII.memThree E z s hz hs (TextII.threeOf z s)).mpr
  Hint (strict := true) "3 が0、1、2のいずれかに等しい場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with h0 | h1 | h2`"
  rcases h with h0 | h1 | h2
  Hint (strict := true) "0に等しい場合です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inl (Or.inl {h0})`"
  exact Or.inl (Or.inl h0)
  Hint (strict := true) "1に等しい場合です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inl (Or.inr {h1})`"
  exact Or.inl (Or.inr h1)
  Hint (strict := true) "2に等しい場合です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inr {h2}`"
  exact Or.inr h2

NewTheorem TextII.firstTwoMem

Conclusion "
### 証明を振り返る
0、1、2 はいずれも 3 の元です。もし 3 がそのいずれかに等しければ 3 は自分自身の元となり、自己所属を禁じる仮定に反します。
"
