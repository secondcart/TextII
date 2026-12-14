import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 38
Title "総仕上げ：全単射なら二つの操作で元に戻る"

Introduction "これまでに証明した二つの一般定理を全単射に適用します。"

/-- 総仕上げ：全単射なら二つの操作で元に戻る。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Bijective f) (S : Set α) (T : Set β) : f ⁻¹' (f '' S) = S ∧ f '' (f ⁻¹' T) = T := by
  Hint "二つの集合の等号を別々に証明します。"
  constructor
  Hint "全単射の単射性を使い、像の逆像が元に戻ることを示します。"
  exact TextII.preimageImageOfInjective f hf.1 S
  Hint "全単射の全射性を使い、逆像の像が元に戻ることを示します。"
  exact TextII.imagePreimageOfSurjective f hf.2 T

NewTheorem TextII.preimageImageOfInjective TextII.imagePreimageOfSurjective TextII.imagePreimageEqInterRange TextII.injectiveOfPreimageImage TextII.preimageEqInverseImage TextII.preimageUnion TextII.preimageInter TextII.preimageCompl TextII.preimageDiff TextII.imageUnion TextII.imageInterOfInjective TextII.imageInterCounterexample TextII.preimageImageCounterexample TextII.imagePreimageCounterexample TextII.squareImageExample TextII.squarePreimageExample

Conclusion "像と逆像の定義、集合演算、単射性・全射性の関係を確認しました。次は合成と単射・全射に進みます。"
