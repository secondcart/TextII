import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 50
Title "三元集合との直積の全射"

Introduction "
第49問の表では、どんな自然数もいずれかの欄に入るでしょうか。番号から行と列を逆算し、特に列が `Fin 3` に収まることを確かめます。
"

/-- 三元集合との直積の全射。 -/
Statement : Function.Surjective TextII.block3 := by
  Hint "任意の番号を取ります。"
  Hint (hidden := true) "入力例　`intro m`"
  intro m
  Hint (strict := true) "3で割った余りは3未満です。"
  Hint (hidden := true) (strict := true) "入力例　`have hm : {m} % 3 < 3 := by omega`"
  have hm : m % 3 < 3 := by omega
  Hint "第49問で復元した二つの成分を使って、どの組を渡せばよいでしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨({m} / 3, ⟨{m} % 3, {hm}⟩), ?_⟩`"
  refine ⟨(m / 3, ⟨m % 3, hm⟩), ?_⟩
  Hint "組の成分を取り出し、3 で割った商と余りから番号を復元する式に直します。"
  Hint (hidden := true) "入力例　`change 3 * ({m} / 3) + {m} % 3 = {m}`"
  change 3 * (m / 3) + m % 3 = m
  Hint "除法の商と余りの関係を利用します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.block3Inj

Conclusion "
### 紙の証明
番号 m を 3 で割ると、商と 3 未満の余りが得られます。余りに範囲の証明を添えて列番号にします。商を 3 倍して余りを加えると m に戻るので、どの番号にも原像があります。
"
