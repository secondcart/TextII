import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 32
Title "偶数添字から第一の列を復元する"

Introduction "
二本の二値列を偶数番目と奇数番目に交互に置きます。どちらも取り出せることを確認してから、三進符号で一本の実数に移します。

Leanの添字は0から始まるので第一の列は偶数添字です。
"

/-- 偶数添字から第一の列を復元する。 -/
Statement (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n) = p.1 n := by
  Hint (strict := true) "偶数の余りを計算します。途中で使う `2 * {n} % 2 = 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hm : (2 * {n}) % 2 = 0 := by omega`"
  have hm : (2 * n) % 2 = 0 := by omega
  Hint (strict := true) "2で割った商を計算します。途中で使う `2 * {n} / 2 = {n}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hd : (2 * {n}) / 2 = {n} := by omega`"
  have hd : (2 * n) / 2 = n := by omega
  Hint (strict := true) "交互配置の定義と二つの等式を使います。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.interleave, {hm}, {hd}]`"
  simp [TextII.interleave, hm, hd]

NewDefinition TextII.interleave
NewTheorem TextII.psiInj

Conclusion "
### 証明を振り返る
交互に並べた列の偶数位置 2n には第一の列の第 n 成分があります。偶数位置だけを順にたどれば第一の列が復元できます。
"
