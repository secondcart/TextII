import Game.Topics.Connectives

World "Connectives"
Level 5
Title "両方真でも選言は真"

Introduction "
6 は偶数であり3の倍数でもあります。`Even n` はある整数 k が存在して n = k + k となる命題、`3 ∣ n` は n = 3 * k となる整数 k が存在する命題です。今回は両方の命題と、それらの選言がすべて真であることを示します。
"

/-- 両方真でも選言は真。 -/
Statement : Even (6 : ℤ) ∧ (3 ∣ (6 : ℤ)) ∧ (Even (6 : ℤ) ∨ 3 ∣ (6 : ℤ)) := by
  Hint (strict := true) "外側の「かつ」で、6 の偶数性と残りの二条件を切り分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "6 は同じ整数を二つ足して作れます。半分の 3 を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨3, ?_⟩`"
  refine ⟨3, ?_⟩
  Hint (strict := true) "選んだ整数を二度足して、6 に戻ることを確認します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num
  Hint (strict := true) "3 で割り切れることと、最後の「または」を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "6 を 3 と何かの積で表すには、商として 2 を選べます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨2, ?_⟩`"
  refine ⟨2, ?_⟩
  Hint (strict := true) "3 と選んだ商を掛けると 6 です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num
  Hint (strict := true) "二つの性質が両方成り立つ場合も「または」は真です。ここでは偶数性をもう一度示します。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  -- 第2手と共通のヒント（変数名はゴールに合わせて表示）
  refine ⟨3, ?_⟩
  -- 第3手と共通のヒント（変数名はゴールに合わせて表示）
  norm_num

Conclusion "
### 証明を振り返る
P,Q の真理値の組は (真,真)、(真,偽)、(偽,真)、(偽,偽) の4通りです。連言は最初の組だけ真、選言は最後の組以外すべて真です。今回の6は最初の組に対応します。
"
