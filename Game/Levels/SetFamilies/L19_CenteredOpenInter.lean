import Game.Doc.Support
import Game.Topics.SetFamilies

World "SetFamilies"
Level 19
Title "原点を中心とする開区間の共通部分"

Introduction "
A_n = (-1/n,1/n) の無限個の共通部分は {0} です。x ≠ 0 なら |x| より小さい半径を選べることを使います。逆方向ではすべての半径が正であることを使います。
"

/-- 原点を中心とする開区間の共通部分。 -/
Statement : (⋂ n, TextII.centeredOpen n) = ({0} : Set ℝ) := by
  Hint "共通部分に残れる実数が 0 だけであることを、元ごとに確かめます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "左の所属をすべての添字についての主張に、右を 0 との等号に直します。"
  Hint (hidden := true) "入力例　`rw [Set.mem_iInter, Set.mem_singleton_iff]`"
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  Hint "どの区間にも入るなら 0 であることと、実際に 0 がどの区間にも入ることを分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず、すべての半径の開区間に入っていると仮定します。"
  Hint (hidden := true) "入力例　`intro hall`"
  intro hall
  Hint "もし 0 からずれていれば、そのずれより小さい半径を取れるはずです。0 でないと仮定します。"
  Hint (hidden := true) "入力例　`by_contra hne`"
  by_contra hne
  Hint (strict := true) "0 でないことから、原点までの距離を表す絶対値は正です。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < |{x}| := abs_pos.mpr {hne}`"
  have hp : 0 < |x| := abs_pos.mpr hne
  Hint (strict := true) "その正の距離より小さい半径を選び、対応する添字を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.existsRadiusLt |{x}| {hp} with ⟨n, hn⟩`"
  rcases TextII.existsRadiusLt |x| hp with ⟨n, hn⟩
  Hint (strict := true) "全区間への所属を、いま選んだ小さな区間に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have hx := {hall} {n}`"
  have hx := hall n
  Hint "選んだ区間への所属を、左右の端点との二つの不等式に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.centeredOpen, Set.mem_Ioo] at {hx}`"
  rw [TextII.centeredOpen, Set.mem_Ioo] at hx
  Hint (strict := true) "両端が半径の正負なので、二つの不等式を絶対値が半径未満という一つの式にまとめられます。"
  Hint (hidden := true) (strict := true) "入力例　`have habs : |{x}| < TextII.radius {n} := abs_lt.mpr {hx}`"
  have habs : |x| < TextII.radius n := abs_lt.mpr hx
  Hint "半径は距離より小さく、距離も半径より小さいことになり、矛盾です。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint "逆向きでは、元が 0 に等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "元を 0 で置き換え、区間の中心についての条件にします。"
  Hint (hidden := true) "入力例　`subst {x}`"
  subst x
  Hint "すべての区間で示すため、添字を任意に固定します。"
  Hint (hidden := true) "入力例　`intro n`"
  intro n
  Hint "0 が開区間に入る条件を、両端点との不等式に戻します。"
  Hint (hidden := true) "入力例　`rw [TextII.centeredOpen, Set.mem_Ioo]`"
  rw [TextII.centeredOpen, Set.mem_Ioo]
  Hint (strict := true) "どんな添字を選んでも半径は正になることを用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hp := TextII.radiusPos {n}`"
  have hp := TextII.radiusPos n
  Hint "左端が 0 より小さいことと、右端が 0 より大きいことに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "正の半径に負号を付けた左端は 0 より小さくなります。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint "右端は半径そのものです。用意した正値性が使えます。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp

NewDefinition TextII.centeredOpen
NewTheorem abs_pos abs_lt TextII.existsRadiusLt Set.mem_Ioo

Conclusion "
### 紙の証明
0 はすべての開区間に入ります。一方、x ≠ 0 なら正の距離 `|x|` より小さな半径 1/n が取れます。その区間に x は入らないので、共通部分に残るのは 0 だけです。Lean の順方向では `by_contra hne` によって x ≠ 0 と仮定して矛盾を導くため、排中律を使います。逆方向には排中律は不要です。
"
