import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 50
Title "三元集合との直積の全射"

Introduction "
番号を 3 個ずつの組に分けます。3 で割った商は組の番号、余りはその組内の位置です。割った余りは `Fin 3` の元として使えます。

途中で `m % 3 < 3` が分かると、どの条件に使えるでしょうか。
"

/-- 三元集合との直積の全射。 -/
Statement : Function.Surjective TextII.block3 := by
  Hint (strict := true) "任意の番号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro m`"
  intro m
  Hint (strict := true) "3で割った余りは3未満です。途中で使う `{m} % 3 < 3` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hm : {m} % 3 < 3 := by omega`"
  have hm : m % 3 < 3 := by omega
  Hint (strict := true) "商と余りを証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨({m} / 3, ⟨{m} % 3, {hm}⟩), ?_⟩`"
  refine ⟨(m / 3, ⟨m % 3, hm⟩), ?_⟩
  Hint (strict := true) "番号の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 3 * ({m} / 3) + {m} % 3 = {m}`"
  change 3 * (m / 3) + m % 3 = m
  Hint (strict := true) "除法の商と余りの関係を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.block3Inj

Conclusion "
### 紙の証明
任意の自然数 m を 3 で割る。商を a、余りを r とすれば r は 0, 1, 2 のどれかであり、組 (a,r) の番号は 3a+r = m である。したがって全射である。
"
