import Game.Topics.OrderRelations

World "OrderRelations"
Level 32
Title "開区間 (0,1) の下限は0"

Introduction "
もし下界 l が正なら、`1 - l` は 1 より小さくなります。第29問で得られる点を第31問の方法で移すと、l との大小はどうなるでしょうか。

任意の下界について `l ≤ 0` を示すとき、第30問と同じく `by_contra` による背理法で排中律を使います。
"

/-- 開区間 (0,1) の下限は0。 -/
Statement : TextII.InfIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 0 := by
  Hint "下界性と最大性に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "区間内の任意の x を取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "0 < {x} から 0 ≤ {x} が従います。"
  Hint (hidden := true) "入力例　`exact le_of_lt {hx}.1`"
  exact le_of_lt hx.1
  Hint "任意の下界 l を取ります。"
  Hint (hidden := true) "入力例　`intro l hl`"
  intro l hl
  Hint "{l} ≤ 0 でないと仮定します。"
  Hint (hidden := true) "入力例　`by_contra h`"
  by_contra h
  Hint (strict := true) "下界 {l} が 0 以下でないという仮定を、狭義不等式に直しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < {l} := lt_of_not_ge {h}`"
  have hp : 0 < l := lt_of_not_ge h
  Hint (strict := true) "正の {l} を 1 から引いた値なら、第29問のどの条件を満たしますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hu : 1 - {l} < (1 : ℝ) := sub_lt_self 1 {hp}`"
  have hu : 1 - l < (1 : ℝ) := sub_lt_self 1 hp
  Hint (strict := true) "1-{l} より大きい区間内の点を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.intervalWitness (1 - {l}) {hu} with ⟨x, hx, hux⟩`"
  rcases TextII.intervalWitness (1 - l) hu with ⟨x, hx, hux⟩
  Hint (strict := true) "第31問を使い、得られた {x} を移した点も区間に属することを確認しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hy : 1 - {x} ∈ Set.Ioo (0 : ℝ) 1 := TextII.reflectInterval {x} {hx}`"
  have hy : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := TextII.reflectInterval x hx
  Hint (strict := true) "その点にも下界の条件が使えます。{l} と反転後の点を比較してください。"
  Hint (hidden := true) (strict := true) "入力例　`have hle : {l} ≤ 1 - {x} := {hl} _ {hy}`"
  have hle : l ≤ 1 - x := hl _ hy
  Hint "反転した点は {l} より小さく矛盾です。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem sub_lt_self TextII.reflectInterval

Conclusion "
### 紙の証明
0 は下界です。正の下界 l があれば、第29問より `1 - l < x` を満たす区間内の点 x があります。第31問より `1 - x` も区間内にあり、`1 - x < l` は下界の条件に反します。したがってすべての下界は 0 以下です。この背理法で排中律を使いました。

### 紙で考える課題

実数の通常の順序で、閉区間 `[0, 1]` と開区間 `(0, 1)` の最大元と上限を比べてください。それぞれ、上限が区間に属するかどうかはどんな違いを生みますか。
"
