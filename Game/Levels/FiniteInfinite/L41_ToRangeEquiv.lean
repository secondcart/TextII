import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 41
Title "像への全単射を作る"

Introduction "
第40問の単射性と第25問の全射性を合わせると、定義域と像の間にどんな対応ができますか。第36問で使った `Equiv.ofBijective` の出番です。
"

/-- 像への全単射を作る。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) : Nonempty (α ≃ Set.range f) := by
  Hint (strict := true) "像への写像は全単射であることを確認します。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : Function.Bijective (TextII.toRange {f}) := ⟨TextII.toRangeInjective {f} {hf}, TextII.toRangeSurjective {f}⟩`"
  have hb : Function.Bijective (TextII.toRange f) := ⟨TextII.toRangeInjective f hf, TextII.toRangeSurjective f⟩
  Hint "全単射から `Equiv` を構成して証人にします。"
  Hint (hidden := true) "入力例　`exact ⟨Equiv.ofBijective (TextII.toRange {f}) {hb}⟩`"
  exact ⟨Equiv.ofBijective (TextII.toRange f) hb⟩

NewTheorem TextII.toRangeInjective

Conclusion "
### 紙の証明
像の元には必ず原像があり、f は単射なのでその原像は一つに決まります。したがって定義域と像の間には全単射があります。Lean では第36問と同様に `Equiv.ofBijective` を使います。原像が一意でも、この定義が逆写像を取り出すときには古典的選択を使います。
"
