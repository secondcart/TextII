import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 1
Title "共通部分と差集合の括弧を移す"

Introduction "
`B` から `C` を除いて `A` との共通部分を取るとき、`C` を除く操作を最後に回してもよいでしょうか。元を一つ固定して、三つの所属条件がどうまとまるか比べましょう。
"

/-- 共通部分と差集合の括弧を移す。 -/
Statement {α : Type*} (A B C : Set α) : A ∩ (B \ C) = (A ∩ B) \ C := by
  Hint "外延性を使い、二つの集合に同じ元が入るか比べます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "所属の同値を二つの含意に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "左辺に属するという仮定を置きます。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "まず共通部分を、続いて差集合の条件を分解します。"
  Hint (hidden := true) "入力例　`rcases {hx} with ⟨ha, hb, hc⟩`"
  rcases hx with ⟨ha, hb, hc⟩
  Hint "二つの所属を先に組にし、最後に非所属を添えます。"
  Hint (hidden := true) "入力例　`exact ⟨⟨{ha}, {hb}⟩, {hc}⟩`"
  exact ⟨⟨ha, hb⟩, hc⟩
  Hint "今度は右辺から左辺へ戻ります。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "差集合の左側にある共通部分をさらに分解します。"
  Hint (hidden := true) "入力例　`rcases {hx} with ⟨⟨ha, hb⟩, hc⟩`"
  rcases hx with ⟨⟨ha, hb⟩, hc⟩
  Hint "後ろの二条件を一組にすれば、左辺の所属になります。"
  Hint (hidden := true) "入力例　`exact ⟨{ha}, {hb}, {hc}⟩`"
  exact ⟨ha, hb, hc⟩

Conclusion "
### 紙の証明
左辺の元は `A` と `B` に属し、`C` には属しません。最初の二条件をまとめると `A ∩ B` の元であり、そこから `C` を除いても残ります。逆に右辺の元は、`A` に属し、かつ `B` に属して `C` に属さないので、左辺にも入ります。
"
