import Game.Topics.Quantifiers

World "Quantifiers"
Level 10
Title "全称量化どうしの交換"

Introduction "
対象の範囲が互いに依存しない場合、同じ種類の量化記号は交換できます。P の引数順は変えません。
"

/-- 全称量化どうしの交換。 -/
Statement {α β : Type*} (P : α → β → Prop) : (∀ x : α, ∀ y : β, P x y) ↔ (∀ y : β, ∀ x : α, P x y) := by
  Hint (strict := true) "二つの全称記号の順を入れ替え、どちらからも元の主張を得られるか調べます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左の全称命題を仮定し、右の記述どおりに y を先に、x を後に固定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h y x`"
  intro h y x
  Hint (strict := true) "仮定が要求する順序は x が先です。固定した順序を逆にして渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} {x} {y}`"
  exact h x y
  Hint (strict := true) "逆向きでは y が先の主張を受け取り、x、y の順に任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro h x y`"
  intro h x y
  Hint (strict := true) "今の仮定には y を先に、x を後に与えれば、求める P x y が得られます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} {y} {x}`"
  exact h y x

Conclusion "
### 証明を振り返る
x と y の範囲はそれぞれ独立に決まっています。どちらから固定しても調べる組 (x,y) は同じです。量化の順序を替えても、P の第一引数は x のままです。
"
