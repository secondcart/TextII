import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 12
Title "順序対の等号と成分の等号"

Introduction "
順序対が等しいことは、対応する二成分がそれぞれ等しいことと同値です。`congrArg f h` は等号 h の両辺に関数 f を適用します。
"

/-- 順序対の等号と成分の等号。 -/
Statement {α β : Type*} (a c : α) (b d : β) : ((a, b) : α × β) = (c, d) ↔ a = c ∧ b = d := by
  Hint "同値を二方向に分けます。最初は `({a}, {b}) = ({c}, {d}) → {a} = {c} ∧ {b} = {d}` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "順序対の等号を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "二つの成分の等号を別々に証明します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "第一成分を取り出す関数を {h} の両辺に適用します。"
  Hint (hidden := true) "入力例　`exact congrArg (fun p : {α} × {β} => p.1) {h}`"
  exact congrArg (fun p : α × β => p.1) h
  Hint "第二成分を取り出す関数を {h} の両辺に適用します。"
  Hint (hidden := true) "入力例　`exact congrArg (fun p : {α} × {β} => p.2) {h}`"
  exact congrArg (fun p : α × β => p.2) h
  Hint "逆方向では成分ごとの等号が仮定です。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "連言を二つの等号に分解します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hac, hbd⟩`"
  rcases h with ⟨hac, hbd⟩
  Hint "{c} を {a} に置き換えます。"
  Hint (hidden := true) "入力例　`subst {c}`"
  subst c
  Hint "{d} を {b} に置き換えます。"
  Hint (hidden := true) "入力例　`subst {d}`"
  subst d
  Hint "同じ順序対どうしの等号です。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewTheorem congrArg Prod.ext Subtype.ext

Conclusion "
### 証明を振り返る
順序対が等しければ同じ位置の成分は等しく、逆に両成分が一致すれば組全体が一致します。二つの等式を同時に確かめる理由です。
"
