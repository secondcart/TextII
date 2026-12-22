import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 49
Title "三元集合との直積の単射"

Introduction "
各行がちょうど 3 個の欄を持つ表を考えます。行番号 a と列番号 r を `3 * a + r.val` にまとめると、番号の重複を防ぐのに `Fin 3` のどの条件が効くでしょうか。
"

/-- 三元集合との直積の単射。 -/
Statement : Function.Injective TextII.block3 := by
  Hint "二つの番号が同じと仮定します。"
  Hint (hidden := true) "入力例　`intro p q h`"
  intro p q h
  Hint "第一の組を分解します。"
  Hint (hidden := true) "入力例　`rcases {p} with ⟨a, r⟩`"
  rcases p with ⟨a, r⟩
  Hint "第二の組を分解します。"
  Hint (hidden := true) "入力例　`rcases {q} with ⟨b, s⟩`"
  rcases q with ⟨b, s⟩
  Hint "二つの番号を行と列の式で書き、3 で割ったときの商と余りを比べます。"
  Hint (hidden := true) "入力例　`change 3 * {a} + {r}.val = 3 * {b} + {s}.val at {h}`"
  change 3 * a + r.val = 3 * b + s.val at h
  Hint (strict := true) "第一の余りは3未満です。"
  Hint (hidden := true) (strict := true) "入力例　`have hr : {r}.val < 3 := {r}.isLt`"
  have hr : r.val < 3 := r.isLt
  Hint (strict := true) "第二の余りも3未満です。"
  Hint (hidden := true) (strict := true) "入力例　`have hs : {s}.val < 3 := {s}.isLt`"
  have hs : s.val < 3 := s.isLt
  Hint (strict := true) "商の一意性を算術で確認します。"
  Hint (hidden := true) (strict := true) "入力例　`have hab : {a} = {b} := by omega`"
  have hab : a = b := by omega
  Hint (strict := true) "商が等しければ余りも等しくなります。"
  Hint (hidden := true) (strict := true) "入力例　`have hrs : {r}.val = {s}.val := by omega`"
  have hrs : r.val = s.val := by omega
  Hint (strict := true) "`Fin`の値の等号から元の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have he : {r} = {s} := Fin.ext {hrs}`"
  have he : r = s := Fin.ext hrs
  Hint "商を同じ値に置き換えます。"
  Hint (hidden := true) "入力例　`subst {b}`"
  subst b
  Hint "余りを同じ値に置き換えます。"
  Hint (hidden := true) "入力例　`subst {s}`"
  subst s
  Hint "同じ組の等号です。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.block3
NewTheorem TextII.unionMapSurj

Conclusion "
### 紙の証明
列番号は 0 以上 3 未満です。二つの番号が等しいとき、3 で割った商が行番号、余りが列番号になるので、それぞれが一致します。列の値の等号を `Fin.ext` で元の等号に戻せば、組も一致します。
"
