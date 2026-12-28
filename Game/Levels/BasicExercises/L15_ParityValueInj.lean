import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 15
Title "番号から元の自然数とビットが決まる"

Introduction "
同じ番号を受け取ったとき、ビットと元の正の自然数は両方とも復元できますか。番号の偶奇が合う場合と合わない場合を分けてみましょう。
"

/-- 番号から元の自然数とビットが決まる。 -/
Statement (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (b c : Bool) (h : TextII.parityValue n b = TextII.parityValue m c) : n = m ∧ b = c := by
  Hint "入力のビットをそれぞれ二通りに分け、四組を調べます。"
  Hint (hidden := true) "入力例　`cases {b} <;> cases {c}`"
  cases b <;> cases c
  Hint "両方とも `false` です。奇数どうしの等式に直します。"
  Hint (hidden := true) "入力例　`change 2 * {n} - 1 = 2 * {m} - 1 at {h}`"
  change 2 * n - 1 = 2 * m - 1 at h
  Hint "正値性を使って元の数を比較し、ビットの一致も添えます。"
  Hint (hidden := true) "入力例　`exact ⟨by omega, rfl⟩`"
  exact ⟨by omega, rfl⟩
  Hint "左だけが `false` です。奇数と偶数の等式に直します。"
  Hint (hidden := true) "入力例　`change 2 * {n} - 1 = 2 * {m} at {h}`"
  change 2 * n - 1 = 2 * m at h
  Hint "異なる偶奇の番号は一致しません。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "今度は偶数と奇数がこの順に並ぶ等式に直します。"
  Hint (hidden := true) "入力例　`change 2 * {n} = 2 * {m} - 1 at {h}`"
  change 2 * n = 2 * m - 1 at h
  Hint "順序が入れ替わっても偶奇の矛盾は同じです。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "両方とも `true` です。二倍どうしの等式に直します。"
  Hint (hidden := true) "入力例　`change 2 * {n} = 2 * {m} at {h}`"
  change 2 * n = 2 * m at h
  Hint "元の数とビットの一致をそれぞれ示します。"
  Hint (hidden := true) "入力例　`exact ⟨by omega, rfl⟩`"
  exact ⟨by omega, rfl⟩

NewTheorem TextII.parityMapValues

Conclusion "
### 紙の証明
`n, m` が正なので、`false` の番号は奇数、`true` の番号は偶数です。番号が同じならビットは一致します。奇数どうしなら両辺に 1 を足し、偶数どうしならそのまま、二倍した数の等式から `n = m` を得ます。
"
