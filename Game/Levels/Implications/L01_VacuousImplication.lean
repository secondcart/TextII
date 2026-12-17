import Game.Topics.Implications

World "Implications"
Level 1
Title "偽の仮定を持つ含意"

Introduction "
3 は 4 の倍数でも偶数でもありません。それでも「3 が 4 の倍数ならば 3 は偶数」は真です。前提を仮定して矛盾を導けば、含意を証明できます。`exfalso` でゴールを `False` に変えてみましょう。
"

/-- 偽の仮定を持つ含意。 -/
Statement : (4 : ℤ) ∣ 3 → Even (3 : ℤ) := by
  Hint "4 が 3 を割り切ると仮定します。前提そのものに注目しましょう。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "前提が不可能なら、3 が偶数であることを直接示す必要はありません。矛盾を目標にします。"
  Hint (hidden := true) "入力例　`exfalso`"
  exfalso
  Hint "3 は 4 の倍数ではありません。割り切れるという仮定を計算で確かめます。"
  Hint (hidden := true) "入力例　`norm_num at {h}`"
  norm_num at h

NewTactic exfalso

Conclusion "
### 証明を振り返る
`4 ∣ (3 : ℤ)` と仮定すると、4 が 3 を割り切ることになり、矛盾します。前提が偽なので、この含意は真です。では、結論の「3 は偶数」だけを取り出すとどうでしょうか。
"
