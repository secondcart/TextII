import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 33
Title "奇数添字から第二の列を復元する"

Introduction "
第32問で読まなかった奇数位置には、第二の列のどの成分が入るでしょうか。
"

/-- 奇数添字から第二の列を復元する。 -/
Statement (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n + 1) = p.2 n := by
  Hint (strict := true) "`2 * {n} + 1` を 2 で割ると、余りはいくつでしょうか。"
  Hint (hidden := true) (strict := true) "入力例　`have hm : (2 * {n} + 1) % 2 = 1 := by omega`"
  have hm : (2 * n + 1) % 2 = 1 := by omega
  Hint (strict := true) "自然数の割り算で `(2 * {n} + 1) / 2` の商を求めます。"
  Hint (hidden := true) (strict := true) "入力例　`have hd : (2 * {n} + 1) / 2 = {n} := by omega`"
  have hd : (2 * n + 1) / 2 = n := by omega
  Hint "`TextII.interleave` を開き、`{hm}` で列を、`{hd}` で位置を決めましょう。"
  Hint (hidden := true) "入力例　`simp [TextII.interleave, {hm}, {hd}]`"
  simp [TextII.interleave, hm, hd]

NewTheorem TextII.interleaveEven

Conclusion "
### 証明を振り返る
位置 `2 * n + 1` の余りは 1、商は `n` です。奇数位置だけを読めば、第二の列を一つも飛ばさずに復元できます。
"
