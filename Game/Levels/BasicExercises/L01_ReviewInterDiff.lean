import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 1
Title "集合演算と要素追跡"

Introduction "
要素追跡で証明しましょう。集合の等号と連言の組み立て方を思い出してください。まず自分で最初の一手を考えてみましょう。
"

/-- 集合演算と要素追跡。 -/
Statement {α : Type*} (A B C : Set α) : A ∩ (B \ C) = (A ∩ B) \ C := by
  Hint (strict := true) "集合の等号を元の所属条件に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "同値を二方向に分けます。最初は `{x} ∈ {A} ∩ ({B} \\ {C}) → {x} ∈ ({A} ∩ {B}) \\ {C}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左側の所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "三つの所属条件に分解します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hx} with ⟨ha, hb, hc⟩`"
  rcases hx with ⟨ha, hb, hc⟩
  Hint (strict := true) "連言の組み立て方を変えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨⟨{ha}, {hb}⟩, {hc}⟩`"
  exact ⟨⟨ha, hb⟩, hc⟩
  Hint (strict := true) "右側の所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "三つの条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hx} with ⟨⟨ha, hb⟩, hc⟩`"
  rcases hx with ⟨⟨ha, hb⟩, hc⟩
  Hint (strict := true) "左側の所属条件を組み立てます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{ha}, {hb}, {hc}⟩`"
  exact ⟨ha, hb, hc⟩

Conclusion "
### 紙の証明
左辺に入るための条件は、A に属し、さらに B に属して C に属さないことである。右辺では A と B の両方に属し、C に属さないことを求める。連言の括り方を変えただけなので二つの集合は等しい。
"
