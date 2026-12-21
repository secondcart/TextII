import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 36
Title "半開区間と閉区間の濃度は等しい"

Introduction "
第33問と第35問の写像は互いに逆でしょうか。逆写像の組になっていなくても、第26問の定理を使うための仮定はそろっていますか。
"

/-- 半開区間と閉区間の濃度は等しい。 -/
Statement : TextII.SameSize TextII.HalfInterval TextII.ClosedInterval := by
  Hint (strict := true) "第26問の定理に、第33問と第35問の単射性を渡しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.schroederBernstein _ _ TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩`"
  rcases TextII.schroederBernstein _ _ TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩
  Hint "`Equiv` を作って濃度の一致を示します。"
  Hint (hidden := true) "入力例　`exact ⟨Equiv.ofBijective {h} {hh}⟩`"
  exact ⟨Equiv.ofBijective h hh⟩

NewTheorem TextII.closedToHalfInj

Conclusion "
### 証明を振り返る
包含と半分にする写像は、どちらも単射です。Schröder–Bernstein の定理で全単射が得られ、`Equiv.ofBijective` で古典的選択を使って逆写像を備えた対応にします。右端を一つ加えても濃度は変わりません。

### 紙で考える課題
A = [0, 1)、B = [0, 1] とし、f は包含、g(x) = x/2 とします。A₀、A₁ から Aₙ の式を予想し、`A*` の外に残る点をすべて挙げてください。第26問の写像を場合分けして書くと、1/2 と 0 はそれぞれどこに写りますか。端点 1 にはどうすれば届きますか。
"
