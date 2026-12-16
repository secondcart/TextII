import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 33
Title "奇数添字から第二の列を復元する"

Introduction "
二本の二値列を偶数番目と奇数番目に交互に置きます。どちらも取り出せることを確認してから、三進符号で一本の実数に移します。

第二の列は奇数添字から復元します。
"

/-- 奇数添字から第二の列を復元する。 -/
Statement (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n + 1) = p.2 n := by
  Hint (strict := true) "奇数の余りを計算します。途中で使う `(2 * {n} + 1) % 2 = 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hm : (2 * {n} + 1) % 2 = 1 := by omega`"
  have hm : (2 * n + 1) % 2 = 1 := by omega
  Hint (strict := true) "自然数の除法では余りを切り捨てます。途中で使う `(2 * {n} + 1) / 2 = {n}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hd : (2 * {n} + 1) / 2 = {n} := by omega`"
  have hd : (2 * n + 1) / 2 = n := by omega
  Hint (strict := true) "交互配置の定義を整理します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.interleave, {hm}, {hd}]`"
  simp [TextII.interleave, hm, hd]

NewTheorem TextII.interleaveEven

Conclusion "
### 証明を振り返る
奇数位置 2n + 1 には第二の列の第 n 成分を置きました。奇数位置を読み取ることで、第一の列と混ぜた後でも第二の列を復元できます。
"
