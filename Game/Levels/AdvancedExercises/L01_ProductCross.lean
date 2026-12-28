import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 1
Title "直積の成分を組み替える"

Introduction "
長方形の向かい合う二つの頂点が `S ×ˢ T` に入っていたら、残りの頂点はどうでしょうか。

第9回で学んだ直積の所属条件を使い、一つ目の点の第一成分と二つ目の点の第二成分を組み合わせます。
"

/-- 直積の成分を組み替える。 -/
Statement {α β : Type*} (S : Set α) (T : Set β) (a a' : α) (b b' : β) (h : (a,b) ∈ S ×ˢ T) (h' : (a',b') ∈ S ×ˢ T) : (a,b') ∈ S ×ˢ T := by
  Hint "`{a} ∈ {S}` と `{b'} ∈ {T}` は、それぞれどの仮定のどちら側にありますか。"
  Hint (hidden := true) "入力例　`exact ⟨{h}.1, {h'}.2⟩`"
  exact ⟨h.1, h'.2⟩

Conclusion "
### 証明を振り返る
`h.1` から `a ∈ S`、`h'.2` から `b' ∈ T` が分かります。直積では、それぞれの条件を満たす成分を自由に組み合わせられます。
"
