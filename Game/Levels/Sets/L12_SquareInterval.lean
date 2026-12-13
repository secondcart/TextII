import Game.Topics.Sets

World "Sets"
Level 12
Title "平方の条件と開区間の一致"

Introduction "
平方が4未満の実数全体が開区間 (-2, 2) に一致することを証明します。集合の部分は外延性、残りは実数の不等式です。平方の非負性と積の正性を使います。
"

/-- 平方の条件と開区間の一致。表示された命題を証明してください。 -/
Statement : TextII.squareBelowFour = Set.Ioo (-2 : ℝ) 2 := by
  Hint "`ext x` で所属条件の同値を示す問題にします。"
  ext x
  Hint "`change {x} ^ 2 < 4 ↔ -2 < {x} ∧ {x} < 2` で条件を展開します。"
  change x ^ 2 < 4 ↔ -2 < x ∧ x < 2
  Hint "`constructor` で二方向に分けます。"
  constructor
  Hint "順方向です。`intro hx`。"
  intro hx
  Hint "`constructor` で二つの不等式に分けます。"
  constructor
  Hint "左端の条件を背理法で示します。`by_contra hn`。"
  by_contra hn
  Hint "否定を `have h : {x} ≤ -2 := le_of_not_gt {hn}` で広義不等式にします。"
  have h : x ≤ -2 := le_of_not_gt hn
  Hint "平方 (x+2)² の非負性と x≤-2 から x²≥4 です。`nlinarith [sq_nonneg ({x} + 2)]`。"
  nlinarith [sq_nonneg (x + 2)]
  Hint "右端も背理法です。`by_contra hn`。"
  by_contra hn
  Hint "`have h : 2 ≤ {x} := le_of_not_gt {hn}` で 2≤x を得ます。"
  have h : 2 ≤ x := le_of_not_gt hn
  Hint "平方 (x−2)² の非負性から矛盾です。`nlinarith [sq_nonneg ({x} - 2)]`。"
  nlinarith [sq_nonneg (x - 2)]
  Hint "逆方向です。`intro h`。"
  intro h
  Hint "`rcases {h} with ⟨hl, hr⟩` で二条件を得ます。"
  rcases h with ⟨hl, hr⟩
  Hint "2−x と x−(−2) の積は正です。`nlinarith [mul_pos (sub_pos.mpr {hr}) (sub_pos.mpr {hl})]` で積を展開した不等式を使います。"
  nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)]

NewDefinition Set.Ioo
NewTheorem le_of_not_gt mul_pos sub_pos

Conclusion "
集合の外延性により不等式の同値へ帰着できました。両端の ±2 は平方が4なので含まれません。講座の積による証明を、ゲームでは一部平方の非負性に置き換えています。
"
