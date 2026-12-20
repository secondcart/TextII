import Game.Topics.OrderRelations

World "OrderRelations"
Level 11
Title "全順序では極大元が最大元になる"

Introduction "
第9問の逆を考えます。全順序なら、B の任意の元 b と極大元 m を比較できます。`R m b` の場合も `R b m` を示すにはどうすればよいでしょうか。

比較の向きは仮定 `ht` から取り出します。その後、`m = b` かどうかを `by_cases` で分けるところで排中律を使います。
"

/-- 全順序では極大元が最大元になる。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (ht : TextII.IsTotalRel R) (hm : TextII.MaximalIn R B m) : TextII.GreatestIn R B m := by
  Hint "所属は極大元の仮定から得られます。"
  Hint (hidden := true) "入力例　`refine ⟨{hm}.1, ?_⟩`"
  refine ⟨hm.1, ?_⟩
  Hint "集合の任意の元 b を取ります。"
  Hint (hidden := true) "入力例　`intro b hb`"
  intro b hb
  Hint (strict := true) "比較可能性から二方向に場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {ht} {b} {m} with hbm | hmb`"
  rcases ht b m with hbm | hmb
  Hint "{b} が {m} 以下ならそのまま成立します。"
  Hint (hidden := true) "入力例　`exact {hbm}`"
  exact hbm
  Hint (strict := true) "逆向きの場合は等号の成立・不成立を調べます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases heq : {m} = {b}`"
  by_cases heq : m = b
  Hint "{b} を {m} に書き換えると、同じ元どうしの比較になります。"
  Hint (hidden := true) "入力例　`rw [← {heq}]`"
  rw [← heq]
  Hint "目標は `{R} {m} {m}` です。反射性を利用します。"
  Hint (hidden := true) "入力例　`exact {hR}.1 {m}`"
  exact hR.1 m
  Hint "等しくない場合は極大性と矛盾することを示します。"
  Hint (hidden := true) "入力例　`exfalso`"
  exfalso
  Hint "真に大きい元 {b} の存在は極大性に反します。"
  Hint (hidden := true) "入力例　`exact {hm}.2 ⟨{b}, {hb}, {hmb}, {heq}⟩`"
  exact hm.2 ⟨b, hb, hmb, heq⟩

NewTheorem TextII.leastMinimal

Conclusion "
### 証明を振り返る
比較可能性から、任意の b について `R b m` または `R m b` が得られます。後者で m と b が等しくなければ極大性に反します。等しければ反射性から `R b m` が従います。排中律を使ったのは、`by_cases` で等号が成り立つかどうかを分けたところです。
"
