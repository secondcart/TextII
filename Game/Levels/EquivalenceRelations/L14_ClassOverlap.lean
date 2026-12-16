import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 14
Title "分割の準備：交わるブロックは一致する"

Introduction "二つのブロックをそれぞれ同値類に置き換え、命題11.4(1)を利用します。"

/-- 分割の準備：交わるブロックは一致する。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S T : Set α) (hS : S ∈ TextII.classes R) (hT : T ∈ TextII.classes R) (x : α) (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  Hint "S の代表元 a と等号を取り出します。"
  Hint (hidden := true) "入力例：`rcases hS with ⟨a, ha⟩`。変数名は画面に合わせてください。"
  rcases hS with ⟨a, ha⟩
  Hint "S を a の同値類に置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint "T の代表元 b と等号を取り出します。"
  Hint (hidden := true) "入力例：`rcases hT with ⟨b, hb⟩`。変数名は画面に合わせてください。"
  rcases hT with ⟨b, hb⟩
  Hint "T を b の同値類に置き換えます。"
  Hint (hidden := true) "入力例：`subst T`。変数名は画面に合わせてください。"
  subst T
  Hint "共通の元 x を使い、命題11.4(1)を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.classEqOfCommon h a b ⟨x, hxS, hxT⟩`。変数名は画面に合わせてください。"
  exact TextII.classEqOfCommon h a b ⟨x, hxS, hxT⟩


Conclusion "分割の第二条件を証明しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 S の代表元 a と等号を取り出します。 Lean：`rcases hS with ⟨a, ha⟩`\n2. 等しい対象を置き換える。 S を a の同値類に置き換えます。 Lean：`subst S`\n3. 仮定を分解し、必要な証人や条件を取り出す。 T の代表元 b と等号を取り出します。 Lean：`rcases hT with ⟨b, hb⟩`\n4. 等しい対象を置き換える。 T を b の同値類に置き換えます。 Lean：`subst T`\n5. 得られた証明を現在の結論に適用する。 共通の元 x を使い、命題11.4(1)を適用します。 Lean：`exact TextII.classEqOfCommon h a b ⟨x, hxS, hxT⟩`"
