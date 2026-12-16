import Game.Topics.OrderRelations
open scoped Classical

World "OrderRelations"
Level 11
Title "全順序では極大元が最大元になる"

Introduction "
最大元は集合の全要素以上の元、極大元は自分より真に上の元がない元です。比較できない二元があると違いが生じます。

半順序一般では逆は成り立ちません。比較可能性がどこで必要なのか確認します。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 全順序では極大元が最大元になる。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (ht : TextII.IsTotalRel R) (hm : TextII.MaximalIn R B m) : TextII.GreatestIn R B m := by
  Hint (strict := true) "所属は極大元の仮定から得られます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{hm}.1, ?_⟩`"
  refine ⟨hm.1, ?_⟩
  Hint (strict := true) "集合の任意の元 b を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro b hb`"
  intro b hb
  Hint (strict := true) "比較可能性から二方向に場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {ht} {b} {m} with hbm | hmb`"
  rcases ht b m with hbm | hmb
  Hint (strict := true) "{b} が {m} 以下ならそのまま成立します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hbm}`"
  exact hbm
  Hint (strict := true) "逆向きの場合は等号の成立・不成立を調べます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases heq : {m} = {b}`"
  by_cases heq : m = b
  Hint (strict := true) "{b} を {m} に書き換えると、同じ元どうしの比較になります。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {heq}]`"
  rw [← heq]
  Hint (strict := true) "目標は `{R} {m} {m}` です。反射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hR}.1 {m}`"
  exact hR.1 m
  Hint (strict := true) "等しくない場合は極大性と矛盾することを示します。"
  Hint (hidden := true) (strict := true) "入力例　`exfalso`"
  exfalso
  Hint (strict := true) "真に大きい元 {b} の存在は極大性に反します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hm}.2 ⟨{b}, {hb}, {hmb}, {heq}⟩`"
  exact hm.2 ⟨b, hb, hmb, heq⟩

NewTheorem TextII.leastMinimal

Conclusion "
### 証明を振り返る
極大元と任意の元を比較します。極大元のほうが小さい向きしか得られなくても、極大性により両者は等しくなります。ここで全順序性が必要です。
"
