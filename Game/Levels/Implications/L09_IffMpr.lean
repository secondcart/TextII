import Game.Topics.Implications

World "Implications"
Level 9
Title "二つの同値をつなぐ"

Introduction "
`h : P ↔ Q` と `k : R ↔ Q` の右側は、どちらも `Q` です。`P` から `Q` を経由して `R` に進むには、二つの同値をそれぞれどの向きに使えばよいでしょうか。

`k.mpr : Q → R` は右から左への含意です。`apply` で結論からさかのぼるときは、最後に使う含意を先に選びます。
"

/-- 二つの同値をつなぐ。 -/
Statement (P Q R : Prop) (h : P ↔ Q) (k : R ↔ Q) (hp : P) : R := by
  Hint "目標の `R` は `{k}` の左側です。右側の `Q` が分かれば `R` が従う向きを使いましょう。"
  Hint (hidden := true) "入力例　`apply {k}.mpr`"
  apply k.mpr
  Hint "今度は `Q` が目標です。`{h}` の左側の `P` から右側の `Q` に進む向きを使います。"
  Hint (hidden := true) "入力例　`apply {h}.mp`"
  apply h.mp
  Hint "最初に与えられた `P` の証明が残りのゴールに一致します。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp

NewTheorem Iff.mpr

Conclusion "
### 紙の証明
`P` が成り立つので、`P ↔ Q` の順方向から `Q` が従います。次に `R ↔ Q` の逆方向から `R` が従います。

紙の上では `h.mp`、`k.mpr` の順に使いました。Lean で結論 `R` からさかのぼると、`apply k.mpr`、`apply h.mp` の順になります。
"
