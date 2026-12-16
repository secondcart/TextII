import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 15
Title "番号から元の自然数とビットが決まる"

Introduction "
正の自然数 n とビットの組に、2n−1 か 2n という連続した二つの番号を割り当てます。出力の偶奇を見ればどちらの式を使ったか分かります。

単射性の算術的な核心を取り出します。自然数の引き算は切り詰められるので、正値性が重要です。
"

/-- 番号から元の自然数とビットが決まる。 -/
Statement (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (b c : Bool) (h : TextII.parityValue n b = TextII.parityValue m c) : n = m ∧ b = c := by
  Hint (strict := true) "ビットの四通りの場合分けを行います。"
  Hint (hidden := true) (strict := true) "入力例　`cases {b} <;> cases {c}`"
  cases b <;> cases c
  Hint (strict := true) "両方がfalseの場合です。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * {n} - 1 = 2 * {m} - 1 at {h}`"
  change 2 * n - 1 = 2 * m - 1 at h
  Hint (strict := true) "自然数の等号とビットの等号を示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨by omega, rfl⟩`"
  exact ⟨by omega, rfl⟩
  Hint (strict := true) "falseとtrueの場合です。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * {n} - 1 = 2 * {m} at {h}`"
  change 2 * n - 1 = 2 * m at h
  Hint (strict := true) "正値性と偶奇により矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "trueとfalseの場合です。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * {n} = 2 * {m} - 1 at {h}`"
  change 2 * n = 2 * m - 1 at h
  Hint (strict := true) "偶奇により矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "両方がtrueの場合です。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * {n} = 2 * {m} at {h}`"
  change 2 * n = 2 * m at h
  Hint (strict := true) "自然数とビットが一致します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨by omega, rfl⟩`"
  exact ⟨by omega, rfl⟩

NewTheorem TextII.parityMapValues

Conclusion "
### 紙の証明
奇数の番号は false、偶数の番号は true からしか作れない。したがって等しい番号のビットは一致する。残った等式は 2n−1 = 2m−1 または 2n = 2m なので n = m を得る。
"
