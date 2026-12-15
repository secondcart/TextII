import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 16
Title "演習28.6-C：単射性"

Introduction "congrArg は部分型の値を比較し、Subtype.ext は値の等号から部分型の等号を作ります。"

/-- 演習28.6-C：単射性。 -/
Statement : Function.Injective TextII.parityMap := by
  Hint "二つの入力と出力の等号を取ります。"
  intro p q h
  Hint "出力の部分型から自然数の値の等号を得ます。"
  have hv := congrArg (fun k : TextII.PosNat => k.val) h
  Hint "写像の定義を展開します。"
  change TextII.parityValue p.1.val p.2 = TextII.parityValue q.1.val q.2 at hv
  Hint "算術的な補助定理を使います。"
  have he := TextII.parityValueInj p.1.val q.1.val p.1.property q.1.property p.2 q.2 hv
  Hint "部分型の等号とビットの等号から順序対の等号を作ります。"
  exact Prod.ext (Subtype.ext he.1) he.2

NewTheorem TextII.parityValueInj

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
