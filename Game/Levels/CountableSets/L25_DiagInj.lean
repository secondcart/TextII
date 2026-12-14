import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 25
Title "対角線の番号付けは単射"

Introduction "対角線の番号付けは単射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 対角線の番号付けは単射。 -/
Statement : Function.Injective TextII.diagCode := by
  Hint "二つの組の番号が等しいと仮定します。"
  intro p q h
  Hint "第一の組を分解します。"
  rcases p with ⟨a, b⟩
  Hint "第二の組を分解します。"
  rcases q with ⟨c, d⟩
  Hint "等しい番号は同じ対角線に属します。"
  have hs := TextII.diagSame a b c d h
  Hint "番号の定義を展開します。"
  change TextII.tri (a + b) + a = TextII.tri (c + d) + c at h
  Hint "三角数の部分を共通にします。"
  rw [hs] at h
  Hint "第一成分が一致します。"
  have ha : a = c := by omega
  Hint "和の一致から第二成分も一致します。"
  have hb : b = d := by omega
  Hint "第一成分を置き換えます。"
  subst c
  Hint "第二成分を置き換えます。"
  subst d
  Hint "同じ順序対の等号です。"
  rfl

NewTheorem TextII.diagSame

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
