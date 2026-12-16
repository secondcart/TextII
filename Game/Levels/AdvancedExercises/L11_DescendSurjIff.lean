import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 11
Title "演習29.2(2)：商型上の全射性の必要十分条件"

Introduction "商型に移っても写像が到達する値は変わりません。"

/-- 演習29.2(2)：商型上の全射性の必要十分条件。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Surjective (TextII.descend s f h) ↔ Function.Surjective f := by
  Hint "同値の二方向を示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "直前の結果を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.descendSurjForward s f h`。変数名は画面に合わせてください。"
  exact TextII.descendSurjForward s f h
  Hint "第16ワールドの逆方向の定理を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.descendSurjective s f h`。変数名は画面に合わせてください。"
  exact TextII.descendSurjective s f h

NewTheorem TextII.descendSurjForward

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値の二方向を示します。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 直前の結果を利用します。 Lean：`exact TextII.descendSurjForward s f h`\n3. 得られた証明を現在の結論に適用する。 第16ワールドの逆方向の定理を利用します。 Lean：`exact TextII.descendSurjective s f h`"
