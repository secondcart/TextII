import Game.Topics.Implications

World "Implications"
Level 1
Title "偽の仮定を持つ含意"

Introduction "
3は4の倍数でも偶数でもありません。それでも「3が4の倍数ならば3は偶数」は真です。仮定が偽なら、その仮定から矛盾を導くことで含意を証明できます。新しい tactic `exfalso` はゴールを False に変更します。
"

/-- 偽の仮定を持つ含意。 -/
Statement : (4 : ℤ) ∣ 3 → Even (3 : ℤ) := by
  Hint (strict := true) "4 が 3 を割り切ると仮定します。前提そのものに注目しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "前提が不可能なら、3 が偶数であることを直接示す必要はありません。矛盾を目標にします。"
  Hint (hidden := true) (strict := true) "入力例　`exfalso`"
  exfalso
  Hint (strict := true) "3 は 4 の倍数ではありません。割り切れるという仮定を計算で確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {h}`"
  norm_num at h

NewTactic exfalso

Conclusion "
### 証明を振り返る
4 が 3 を割り切る整数の商はありません。前提を満たす場合が一つもないため、含意には反例がありません。結論の「3 は偶数」だけなら偽です。
"
