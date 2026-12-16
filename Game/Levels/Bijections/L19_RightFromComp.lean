import Game.Topics.Bijections

World "Bijections"
Level 19
Title "合成の等号から右逆写像の条件へ"

Introduction "今度は終域上の合成写像を考えます。"

/-- 合成の等号から右逆写像の条件へ。 -/
Statement {α β : Type*} {f : α → β} {g : β → α} (hr : f ∘ g = id) : Function.RightInverse g f := by
  Hint "任意の出力 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "写像の等号の両辺を y に適用します。"
  Hint (hidden := true) "入力例：`exact congrArg (fun k : β → β => k y) hr`。変数名は画面に合わせてください。"
  exact congrArg (fun k : β → β => k y) hr


Conclusion "両側の合成の等号から、点ごとの逆写像の条件を取り出せるようになりました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の出力 y を取ります。 Lean：`intro y`\n2. 得られた証明を現在の結論に適用する。 写像の等号の両辺を y に適用します。 Lean：`exact congrArg (fun k : β → β => k y) hr`"
