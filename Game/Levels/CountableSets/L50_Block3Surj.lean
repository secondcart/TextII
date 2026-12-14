import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 50
Title "演習19.8-B：三元集合との直積の全射"

Introduction "演習19.8-B：三元集合との直積の全射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 演習19.8-B：三元集合との直積の全射。 -/
Statement : Function.Surjective TextII.block3 := by
  Hint "任意の番号を取ります。"
  intro m
  Hint "3で割った余りは3未満です。"
  have hm : m % 3 < 3 := by omega
  Hint "商と余りを証人にします。"
  refine ⟨(m / 3, ⟨m % 3, hm⟩), ?_⟩
  Hint "番号の定義を展開します。"
  change 3 * (m / 3) + m % 3 = m
  Hint "除法の商と余りの関係を利用します。"
  omega

NewTheorem TextII.block3Inj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
