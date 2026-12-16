import Game.Topics.Connectives

World "Connectives"
Level 12
Title "連言"

Introduction "
ここからはP(n) を n が偶数、Q(n) を n が3の倍数とします。まず P(n) ∧ Q(n) を日本語で読んでから証明しましょう。
"

/-- 連言。 -/
Statement (n : ℤ) (he : Even n) (h3 : 3 ∣ n) : Even n ∧ 3 ∣ n := by
  Hint (strict := true) "二つの仮定は結論の連言の左右に対応します。まず結論を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左の条件は n の偶数性です。偶数だという仮定を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {he}`"
  exact he
  Hint (strict := true) "右の条件は 3 が n を割り切ることです。残る仮定が使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h3}`"
  exact h3

Conclusion "
### 紙の証明
n が偶数である証明と、3 が n を割り切る証明を一組にすれば、両方が成立することを示せます。どちらを先に渡すかは連言の左右で決まります。
"
