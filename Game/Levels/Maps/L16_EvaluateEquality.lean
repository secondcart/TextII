import Game.Topics.Maps

World "Maps"
Level 16
Title "写像の等号から値の等号へ"

Introduction "
congrArg は等号の両辺に同じ関数を適用します。ここでは写像を受け取り入力 x における値を返す関数を使います。
"

/-- 写像の等号から値の等号へ。 -/
Statement {α β : Type*} (f g : α → β) (h : f = g) (x : α) : f x = g x := by
  Hint (strict := true) "入力 {x} で評価する写像を等号の両辺に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact congrArg (fun k : {α} → {β} => k {x}) {h}`"
  exact congrArg (fun k : α → β => k x) h

Conclusion "
### 証明を振り返る
等しい二写像を一つの入力 x で評価すれば、得られる値も等しくなります。関数の外延性と逆向きの使い方です。
"
