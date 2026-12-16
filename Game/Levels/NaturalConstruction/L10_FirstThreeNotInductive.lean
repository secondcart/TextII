import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 10
Title "演習25.1(3)：0、1、2だけの集合は帰納的でない"

Introduction "演習25.1(3)：0、1、2だけの集合は帰納的でない。仮定と証明目標を確認しましょう。"

/-- 演習25.1(3)：0、1、2だけの集合は帰納的でない。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : ¬ TextII.IsInductiveSet z s ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  Hint "この集合が帰納的だと仮定します。"
  Hint (hidden := true) "入力例：`intro hI`。変数名は画面に合わせてください。"
  intro hI
  Hint (strict := true) "2 は集合の元です。"
  Hint (hidden := true) "入力例：`have h2 : TextII.twoOf z s ∈ (\\{z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))))`。変数名は画面に合わせてください。"
  have h2 : TextII.twoOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))))
  Hint (strict := true) "後者の閉性から3も属することになります。"
  Hint (hidden := true) "入力例：`have h3 : TextII.threeOf z s ∈ (\\{z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := hI.2 (TextII.twoOf z s) h2`。変数名は画面に合わせてください。"
  have h3 : TextII.threeOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := hI.2 (TextII.twoOf z s) h2
  Hint "前問の非所属に矛盾します。"
  Hint (hidden := true) "入力例：`exact TextII.threeNotMember E z s hz hs hNo h3`。変数名は画面に合わせてください。"
  exact TextII.threeNotMember E z s hz hs hNo h3

NewTheorem TextII.threeNotMember

Conclusion "演習25.1(3)：0、1、2だけの集合は帰納的でないを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 この集合が帰納的だと仮定します。 Lean：`intro hI`\n2. 後で利用する中間結果を証明する。 2 は集合の元です。 Lean：`have h2 : TextII.twoOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))))`\n3. 後で利用する中間結果を証明する。 後者の閉性から3も属することになります。 Lean：`have h3 : TextII.threeOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := hI.2 (TextII.twoOf z s) h2`\n4. 得られた証明を現在の結論に適用する。 前問の非所属に矛盾します。 Lean：`exact TextII.threeNotMember E z s hz hs hNo h3`"
