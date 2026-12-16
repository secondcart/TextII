import Game.Topics.OrderRelations

World "OrderRelations"
Level 32
Title "開区間 (0,1) の下限は0"

Introduction "
端点を含まない区間でも上限や下限は存在します。候補と端点の中点を取ると、より鋭い評価を探せます。

上限の証明を反転して下限を示します。
"

/-- 開区間 (0,1) の下限は0。 -/
Statement : TextII.InfIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 0 := by
  Hint (strict := true) "下界性と最大性に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "区間内の任意の x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "0 < {x} から 0 ≤ {x} が従います。"
  Hint (hidden := true) (strict := true) "入力例　`exact le_of_lt {hx}.1`"
  exact le_of_lt hx.1
  Hint (strict := true) "任意の下界 l を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro l hl`"
  intro l hl
  Hint (strict := true) "{l} ≤ 0 でないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra h`"
  by_contra h
  Hint (strict := true) "途中で使う `0 < {l}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < {l} := lt_of_not_ge {h}`"
  have hp : 0 < l := lt_of_not_ge h
  Hint (strict := true) "1-{l} は 1 未満です。途中で使う `1 - {l} < 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hu : 1 - {l} < (1 : ℝ) := sub_lt_self 1 {hp}`"
  have hu : 1 - l < (1 : ℝ) := sub_lt_self 1 hp
  Hint (strict := true) "1-{l} より大きい区間内の点を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.intervalWitness (1 - {l}) {hu} with ⟨x, hx, hux⟩`"
  rcases TextII.intervalWitness (1 - l) hu with ⟨x, hx, hux⟩
  Hint (strict := true) "点を 1-{x} に反転します。途中で使う `1 - {x} ∈ Ioo 0 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hy : 1 - {x} ∈ Set.Ioo (0 : ℝ) 1 := TextII.reflectInterval {x} {hx}`"
  have hy : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := TextII.reflectInterval x hx
  Hint (strict := true) "下界の性質を使います。途中で使う `{l} ≤ 1 - {x}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hle : {l} ≤ 1 - {x} := {hl} _ {hy}`"
  have hle : l ≤ 1 - x := hl _ hy
  Hint (strict := true) "反転した点は {l} より小さく矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem sub_lt_self TextII.reflectInterval

Conclusion "
### 紙の証明
区間の各元は正なので 0 は下界です。正の下界があれば、それより小さな正の区間内の点が取れて矛盾します。例えば下界は 1/2 以下なので、その下界の半分を使えます。よって下限は 0 です。
"
