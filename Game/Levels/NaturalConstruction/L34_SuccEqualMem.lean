import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 34
Title "後者が等しく元が異なるなら所属が成立する"

Introduction "後者が等しく元が異なるなら所属が成立する。仮定と証明目標を確認しましょう。"

/-- 後者が等しく元が異なるなら所属が成立する。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (h : s x = s y) (hne : x ≠ y) : E x y := by
  Hint "x は自身の後者に属します。"
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  Hint "後者の等号を利用します。"
  rw [h] at hx
  Hint "後者の所属条件を二つの場合に分けます。"
  rcases (hs y x).mp hx with hm | heq
  Hint "元の集合への所属なら結論です。"
  exact hm
  Hint "x と y が等しい場合は仮定に矛盾します。"
  exact False.elim (hne heq)

NewTheorem TextII.succNotZero

Conclusion "後者が等しく元が異なるなら所属が成立するを証明できました。"
