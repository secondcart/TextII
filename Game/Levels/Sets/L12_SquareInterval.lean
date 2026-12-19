import Game.Topics.Sets

World "Sets"
Level 12
Title "平方の条件と開区間の一致"

Introduction "
平方が4未満の実数全体が開区間 (-2, 2) に一致することを証明します。集合の部分は外延性、残りは実数の不等式です。平方の非負性と積の正性を使います。
"

/-- 平方の条件と開区間の一致。 -/
Statement : TextII.squareBelowFour = Set.Ioo (-2 : ℝ) 2 := by
  Hint "二つの集合が同じ実数を含むかどうかを、任意の x で調べます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "左の所属は二乗の条件、右の所属は二つの端点との厳密な不等式です。"
  Hint (hidden := true) "入力例　`change {x} ^ 2 < 4 ↔ -2 < {x} ∧ {x} < 2`"
  change x ^ 2 < 4 ↔ -2 < x ∧ x < 2
  Hint "二乗の条件から区間に入る向きと、区間から二乗を評価する向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず x² が 4 未満だと仮定します。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "下端 −2 より大きいことと、上端 2 より小さいことの両方が必要です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "下側の不等式が破れたと仮定し、二乗が 4 未満であることと矛盾させます。"
  Hint (hidden := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "−2 より大きくなければ、x は −2 以下です。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {x} ≤ -2 := le_of_not_gt {hn}`"
  have h : x ≤ -2 := le_of_not_gt hn
  Hint "x が −2 以下なら、二乗はどれほどの大きさになりますか。端点までの差の平方が非負であることを利用しましょう。"
  Hint (hidden := true) "入力例　`nlinarith [sq_nonneg ({x} + 2)]`"
  nlinarith [sq_nonneg (x + 2)]
  Hint "今度は上側の不等式が破れたと仮定します。"
  Hint (hidden := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "2 より小さくないので、x は 2 以上です。"
  Hint (hidden := true) (strict := true) "入力例　`have h : 2 ≤ {x} := le_of_not_gt {hn}`"
  have h : 2 ≤ x := le_of_not_gt hn
  Hint "今度は x が 2 以上です。上側の端点までの差の平方の非負性から、最初の仮定に矛盾する評価を作りましょう。"
  Hint (hidden := true) "入力例　`nlinarith [sq_nonneg ({x} - 2)]`"
  nlinarith [sq_nonneg (x - 2)]
  Hint "逆向きでは x が二つの端点の間にあるとします。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "左右の端点までの距離が正になるよう、二つの不等式を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hl, hr⟩`"
  rcases h with ⟨hl, hr⟩
  Hint "二つの端点との不等式から、それぞれ正の差を作れます。差の積を展開すると、二乗の評価につながるでしょうか。"
  Hint (hidden := true) "入力例　`nlinarith [mul_pos (sub_pos.mpr {hr}) (sub_pos.mpr {hl})]`"
  nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)]

NewDefinition Set.Ioo
NewTheorem le_of_not_gt mul_pos sub_pos

Conclusion "
### 紙の証明
x² < 4 なら x ≤ −2 と x ≥ 2 はともに不可能なので −2 < x < 2 です。Lean ではこの二つの可能性を排除するために `by_contra` を2回使いました。ここでは実数の順序について排中律による背理法を使っています。逆にこの区間では 2−x と 2+x がともに正で、積 4−x² も正です。この向きは二つの正の差から直接示せます。等号になる二つの端点は含まれません。

### 紙で考える課題
任意の実数 x について、`x ^ 2 < 4` と `-2 < x ∧ x < 2` が同値であることを紙で証明しましょう。因数分解 $(2-x)(2+x)=4-x^2$ を利用し、積が正のときに二つの因数がともに負になる可能性も調べてください。端点で何が起きるかも確かめましょう。
"
