import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 49
Title "演習19.8-A：三元集合との直積の単射"

Introduction "演習19.8-A：三元集合との直積の単射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 演習19.8-A：三元集合との直積の単射。 -/
Statement : Function.Injective TextII.block3 := by
  Hint "二つの番号が同じと仮定します。"
  intro p q h
  Hint "第一の組を分解します。"
  rcases p with ⟨a, r⟩
  Hint "第二の組を分解します。"
  rcases q with ⟨b, s⟩
  Hint "番号付けの式を展開します。"
  change 3 * a + r.val = 3 * b + s.val at h
  Hint "第一の余りは3未満です。"
  have hr : r.val < 3 := r.isLt
  Hint "第二の余りも3未満です。"
  have hs : s.val < 3 := s.isLt
  Hint "商の一意性を算術で確認します。"
  have hab : a = b := by omega
  Hint "商が等しければ余りも等しくなります。"
  have hrs : r.val = s.val := by omega
  Hint "Finの値の等号から元の等号を得ます。"
  have he : r = s := Fin.ext hrs
  Hint "商を同じ値に置き換えます。"
  subst b
  Hint "余りを同じ値に置き換えます。"
  subst s
  Hint "同じ組の等号です。"
  rfl

NewDefinition TextII.block3
NewTheorem TextII.unionMapSurj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
