import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 32
Title "偶数添字から第一の列を復元する"

Introduction "
二本の列を一本に交互に並べたとき、第一の列の位置 `n` はどこに移るでしょうか。

`TextII.interleave p` は位置を 2 で割り、余りで元の列を、商でその列の中の位置を決めます。先頭の番号は 0 です。
"

/-- 偶数添字から第一の列を復元する。 -/
Statement (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n) = p.1 n := by
  Hint (strict := true) "`2 * {n}` を 2 で割った余りを `omega` で求めましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hm : (2 * {n}) % 2 = 0 := by omega`"
  have hm : (2 * n) % 2 = 0 := by omega
  Hint (strict := true) "同じ割り算の商も求めて、元の位置を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`have hd : (2 * {n}) / 2 = {n} := by omega`"
  have hd : (2 * n) / 2 = n := by omega
  Hint "`{hm}` と `{hd}` で、分岐と添字をそれぞれ簡単にします。"
  Hint (hidden := true) "入力例　`simp [TextII.interleave, {hm}, {hd}]`"
  simp [TextII.interleave, hm, hd]

NewDefinition TextII.interleave
NewTheorem TextII.psiInj

Conclusion "
### 証明を振り返る
位置 `2 * n` の余りは 0、商は `n` です。偶数位置だけを読めば、第一の列が順番どおりに戻ります。
"
