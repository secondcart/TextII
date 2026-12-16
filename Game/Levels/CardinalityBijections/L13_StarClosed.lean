import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 13
Title "A* は合成写像について閉じている"

Introduction "
B からの写像 g で届かない点を出発点にします。f で B へ、g で A へ戻る操作を繰り返して得た集合の和を星印の集合と呼びます。

所属する段階 n を取り出し、次の段階 n+1 に移ることを証明します。
"

/-- A* は合成写像について閉じている。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : g (f a) ∈ TextII.sbStar f g := by
  Hint (strict := true) "所属する段階 n を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases (TextII.sbStarMem {f} {g} {a}).mp {ha} with ⟨n, hn⟩`"
  rcases (TextII.sbStarMem f g a).mp ha with ⟨n, hn⟩
  Hint (strict := true) "和集合への所属を存在命題に変換します。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.sbStarMem {f} {g} ({g} ({f} {a}))).mpr`"
  apply (TextII.sbStarMem f g (g (f a))).mpr
  Hint (strict := true) "次の段階を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{n} + 1, ?_⟩`"
  refine ⟨n + 1, ?_⟩
  Hint (strict := true) "像の証人は元の入力 {a} です。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{a}, {hn}, rfl⟩`"
  exact ⟨a, hn, rfl⟩

NewTheorem TextII.sbStarMem

Conclusion "
### 証明を振り返る
A* に入る元は、ある段階 Aₙ に現れます。その元に g ∘ f を施した結果は次の段階に入るので、やはり A* に属します。
"
