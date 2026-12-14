import Game.Topics.Maps

World "Maps"
Level 16
Title "写像の等号から値の等号へ"

Introduction "congrArg は等号の両辺に同じ関数を適用します。ここでは写像を受け取り入力 x における値を返す関数を使います。"

/-- 写像の等号から値の等号へ。表示された命題を証明してください。 -/
Statement {α β : Type*} (f g : α → β) (h : f = g) (x : α) : f x = g x := by
  Hint "入力 x で評価する写像を等号の両辺に適用します。"
  exact congrArg (fun k : α → β => k x) h

Conclusion "funext と反対方向の推論です。"
