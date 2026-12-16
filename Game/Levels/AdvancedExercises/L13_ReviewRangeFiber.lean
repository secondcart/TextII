import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 13
Title "像の元の等号からファイバーの同値関係"

Introduction "
同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

同じ値に写る元を同一視する関係です。
"

/-- 像の元の等号からファイバーの同値関係。 -/
Statement {α β : Type*} (f : α → β) (a b : α) (h : TextII.toRange f a = TextII.toRange f b) : (TextII.fiberSetoid f).r a b := by
  Hint (strict := true) "部分型の値だけを比較します。"
  Hint (hidden := true) (strict := true) "入力例　`exact congrArg (fun y : Set.range {f} => y.val) {h}`"
  exact congrArg (fun y : Set.range f => y.val) h

NewTheorem TextII.descendRange

Conclusion "
### 証明を振り返る
像の元として一致すれば、その値である二つの出力は等しくなります。これは二つの入力が同じファイバーに属するという条件です。
"
