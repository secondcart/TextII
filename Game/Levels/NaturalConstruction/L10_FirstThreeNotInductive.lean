import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 10
Title "演習25.1(3)：0、1、2だけの集合は帰納的でない"

Introduction "演習25.1(3)：0、1、2だけの集合は帰納的でない。仮定と証明目標を確認しましょう。"

/-- 演習25.1(3)：0、1、2だけの集合は帰納的でない。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : ¬ TextII.IsInductiveSet z s ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  Hint "この集合が帰納的だと仮定します。"
  intro hI
  Hint "2 は集合の元です。"
  have h2 : TextII.twoOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))))
  Hint "後者の閉性から3も属することになります。"
  have h3 : TextII.threeOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := hI.2 (TextII.twoOf z s) h2
  Hint "前問の非所属に矛盾します。"
  exact TextII.threeNotMember E z s hz hs hNo h3

NewTheorem TextII.threeNotMember

Conclusion "演習25.1(3)：0、1、2だけの集合は帰納的でないを証明できました。"
