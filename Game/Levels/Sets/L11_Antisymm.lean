import Game.Topics.Sets

World "Sets"
Level 11
Title "双方向の包含から等号を得る"

Introduction "
前問で証明した内容は Mathlib にも Set.Subset.antisymm として用意されています。一般の定理を使う練習です。
"

/-- 双方向の包含から等号を得る。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B := by
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact Set.Subset.antisymm {hAB} {hBA}` で双方向の包含を渡します。"
  exact Set.Subset.antisymm hAB hBA

NewTheorem Set.Subset.antisymm TextII.eqIffSubsetBoth

Conclusion "
この定理は集合の包含の反対称性を表します。前問の外延性による証明と同じ数学的な根拠です。
"
