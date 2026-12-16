import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 49
Title "三元集合との直積の単射"

Introduction "
番号を 3 個ずつの組に分けます。3 で割った商は組の番号、余りはその組内の位置です。割った余りは `Fin 3` の元として使えます。

途中で `↑r < 3` が分かると、どの条件に使えるでしょうか。
"

/-- 三元集合との直積の単射。 -/
Statement : Function.Injective TextII.block3 := by
  Hint (strict := true) "二つの番号が同じと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro p q h`"
  intro p q h
  Hint (strict := true) "第一の組を分解します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {p} with ⟨a, r⟩`"
  rcases p with ⟨a, r⟩
  Hint (strict := true) "第二の組を分解します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {q} with ⟨b, s⟩`"
  rcases q with ⟨b, s⟩
  Hint (strict := true) "番号付けの式を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 3 * {a} + {r}.val = 3 * {b} + {s}.val at {h}`"
  change 3 * a + r.val = 3 * b + s.val at h
  Hint (strict := true) "第一の余りは3未満です。途中で使う `↑{r} < 3` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hr : {r}.val < 3 := {r}.isLt`"
  have hr : r.val < 3 := r.isLt
  Hint (strict := true) "第二の余りも3未満です。途中で使う `↑{s} < 3` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hs : {s}.val < 3 := {s}.isLt`"
  have hs : s.val < 3 := s.isLt
  Hint (strict := true) "商の一意性を算術で確認します。途中で使う `{a} = {b}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hab : {a} = {b} := by omega`"
  have hab : a = b := by omega
  Hint (strict := true) "商が等しければ余りも等しくなります。途中で使う `↑{r} = ↑{s}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hrs : {r}.val = {s}.val := by omega`"
  have hrs : r.val = s.val := by omega
  Hint (strict := true) "Finの値の等号から元の等号を得ます。途中で使う `{r} = {s}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he : {r} = {s} := Fin.ext {hrs}`"
  have he : r = s := Fin.ext hrs
  Hint (strict := true) "商を同じ値に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {b}`"
  subst b
  Hint (strict := true) "余りを同じ値に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {s}`"
  subst s
  Hint (strict := true) "同じ組の等号です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.block3
NewTheorem TextII.unionMapSurj

Conclusion "
### 紙の証明
3a+r という番号を 3 で割ると、0 ≤ r < 3 だから商 a と余り r が復元できる。二つの番号が等しければ商も余りもそれぞれ等しいため、元の組が一致する。
"
