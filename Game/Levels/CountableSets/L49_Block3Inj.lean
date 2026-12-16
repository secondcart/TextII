import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 49
Title "演習19.8-A：三元集合との直積の単射"

Introduction "演習19.8-A：三元集合との直積の単射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 演習19.8-A：三元集合との直積の単射。 -/
Statement : Function.Injective TextII.block3 := by
  Hint "二つの番号が同じと仮定します。"
  Hint (hidden := true) "入力例：`intro p q h`。変数名は画面に合わせてください。"
  intro p q h
  Hint "第一の組を分解します。"
  Hint (hidden := true) "入力例：`rcases p with ⟨a, r⟩`。変数名は画面に合わせてください。"
  rcases p with ⟨a, r⟩
  Hint "第二の組を分解します。"
  Hint (hidden := true) "入力例：`rcases q with ⟨b, s⟩`。変数名は画面に合わせてください。"
  rcases q with ⟨b, s⟩
  Hint "番号付けの式を展開します。"
  Hint (hidden := true) "入力例：`change 3 * a + r.val = 3 * b + s.val at h`。変数名は画面に合わせてください。"
  change 3 * a + r.val = 3 * b + s.val at h
  Hint (strict := true) "第一の余りは3未満です。"
  Hint (hidden := true) "入力例：`have hr : r.val < 3 := r.isLt`。変数名は画面に合わせてください。"
  have hr : r.val < 3 := r.isLt
  Hint (strict := true) "第二の余りも3未満です。"
  Hint (hidden := true) "入力例：`have hs : s.val < 3 := s.isLt`。変数名は画面に合わせてください。"
  have hs : s.val < 3 := s.isLt
  Hint (strict := true) "商の一意性を算術で確認します。"
  Hint (hidden := true) "入力例：`have hab : a = b := by omega`。変数名は画面に合わせてください。"
  have hab : a = b := by omega
  Hint (strict := true) "商が等しければ余りも等しくなります。"
  Hint (hidden := true) "入力例：`have hrs : r.val = s.val := by omega`。変数名は画面に合わせてください。"
  have hrs : r.val = s.val := by omega
  Hint (strict := true) "Finの値の等号から元の等号を得ます。"
  Hint (hidden := true) "入力例：`have he : r = s := Fin.ext hrs`。変数名は画面に合わせてください。"
  have he : r = s := Fin.ext hrs
  Hint "商を同じ値に置き換えます。"
  Hint (hidden := true) "入力例：`subst b`。変数名は画面に合わせてください。"
  subst b
  Hint "余りを同じ値に置き換えます。"
  Hint (hidden := true) "入力例：`subst s`。変数名は画面に合わせてください。"
  subst s
  Hint "同じ組の等号です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.block3
NewTheorem TextII.unionMapSurj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの番号が同じと仮定します。 Lean：`intro p q h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 第一の組を分解します。 Lean：`rcases p with ⟨a, r⟩`\n3. 仮定を分解し、必要な証人や条件を取り出す。 第二の組を分解します。 Lean：`rcases q with ⟨b, s⟩`\n4. 定義上等しい具体的な式に読み替える。 番号付けの式を展開します。 Lean：`change 3 * a + r.val = 3 * b + s.val at h`\n5. 後で利用する中間結果を証明する。 第一の余りは3未満です。 Lean：`have hr : r.val < 3 := r.isLt`\n6. 後で利用する中間結果を証明する。 第二の余りも3未満です。 Lean：`have hs : s.val < 3 := s.isLt`\n7. 後で利用する中間結果を証明する。 商の一意性を算術で確認します。 Lean：`have hab : a = b := by omega`\n8. 後で利用する中間結果を証明する。 商が等しければ余りも等しくなります。 Lean：`have hrs : r.val = s.val := by omega`\n9. 後で利用する中間結果を証明する。 Finの値の等号から元の等号を得ます。 Lean：`have he : r = s := Fin.ext hrs`\n10. 等しい対象を置き換える。 商を同じ値に置き換えます。 Lean：`subst b`\n11. 等しい対象を置き換える。 余りを同じ値に置き換えます。 Lean：`subst s`\n12. 両辺が定義上等しいことを確認する。 同じ組の等号です。 Lean：`rfl`"
