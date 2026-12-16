import Game.Topics.Connectives

World "Connectives"
Level 2
Title "命題関数と連言"

Introduction "
`TextII.inside x` は `x > 0 ∧ x < 1` と定義した命題関数です。第1回で学んだ命題関数を、連言と組み合わせます。両方の不等式が仮定にあります。
"

/-- 命題関数と連言。 -/
Statement (x : ℝ) (h₀ : x > 0) (h₁ : x < 1) : TextII.inside x := by
  Hint (strict := true) "開区間に入るという条件を、左右の端点との大小関係に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.inside`"
  unfold TextII.inside
  Hint (strict := true) "下端より大きいことと上端より小さいことを別々に示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "下端の 0 に関する不等式は、最初の仮定です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h₀}`"
  exact h₀
  Hint (strict := true) "上端の 1 に関する不等式には、もう一つの仮定を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h₁}`"
  exact h₁

NewDefinition TextII.inside

Conclusion "
### 紙の証明
inside の定義を開くと、x が 0 より大きく、かつ 1 より小さいという二条件になる。仮定の一つ目が下端に関する条件で、二つ目が上端に関する条件なので、両者を合わせればよい。

連言を証明するには両方を示します。`constructor` の後は先頭のゴールから順に処理します。
"
