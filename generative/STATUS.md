# الحالة المرجعية للفرع
**28/11/2026 — الإصدار 1.4 — GP-S03**

| البند | الحالة |
|---|---|
| قرار المؤلف | تخصيص الأولية بالنسبة للتفاعلات البنائية/التوليدية ثم دراسة أنواع التفاعلات الأخرى |
| نقطة الانطلاق | main @ b04e8b106b60027c142ef4cb63d208a9c9e16bbb |
| المادة الموروثة | 58 دراسة، T01–T243، بحسب README الأصلي |
| دراسات محلية جديدة | 3 — GP-S01–GP-S03 مكتملة |
| قضايا محلية مسجلة | 14 — GP-T01–GP-T14؛ لا ادعاء جدة |
| ادعاء أسبقية جديد | لا يوجد |
| تحكيم خارجي جديد أو تشغيل Lean محلي جديد | لا يوجد |
| تصنيف عام للتفاعلات | غير محسوم |
| تعريف عام موحد للأولية | غير محسوم |

## الفروع وعلاقتها بهذا المسار
- [main عند نقطة الانطلاق](https://github.com/scientifica007/Primes_Study/tree/b04e8b106b60027c142ef4cb63d208a9c9e16bbb): البحث الرياضي الأساسي؛ مادة موروثة لا يعاد إنجازها آليًا.
- [research/scientific-priority](https://github.com/scientifica007/Primes_Study/tree/research/scientific-priority): تحقيق الأسبقية، ومنه P03. رأسه عند فحص التأسيس 3787dd66f75628d741b08bf1844d3a4a1d0aa7ba؛ لا يدمج هنا تلقائيًا.
- [research/formal-verification](https://github.com/scientifica007/Primes_Study/tree/research/formal-verification): التحقق الصوري Lean.
- [research/philosophical-foundations](https://github.com/scientifica007/Primes_Study/tree/research/philosophical-foundations): المسار الفلسفي الأول.
- [research/philosophical-generative-limits](https://github.com/scientifica007/Primes_Study/tree/research/philosophical-generative-limits): المسار الفلسفي الثاني الأوسع؛ ليس هذا الفرع بديلًا عنه. لا يُفترض أن الأولية مقصورة على الكائن أو التوليد.
- [research/generative-primality](https://github.com/scientifica007/Primes_Study/tree/research/generative-primality): تخصيص جديد، مستقل عن الفروع السابقة، لدراسة التفاعلات البنائية/التوليدية.

## سجل الأسبقية عند التأسيس
معيار irreducibility في الجبر الشامل له سوابق موثقة في السجل الموروث؛ لا ادعاء جدته. تستدعي المراجعة اللاحقة الاطلاع على Bergman–Slutzki (2002)، Proposition 3.8، [النص](https://faculty.sites.iastate.edu/cbergman/files/inline-files/frattini.pdf)، وعلى سوابق التوليد الضربي للصفر والواحد. وردت في المحادثة أيضًا إحالات إلى Lyapin وآخرين (1972)، Sakarovitch (2009)، Grabmayr، ونص عام لـAmmar Moussa (2025). هذه الأخيرة إحالات للاستقصاء لا تُمنح حالة تحقق جديدة بمجرد نقلها هنا؛ لا تدّعِ القراءة أو الأسبقية استنادًا إليها وحدها. انظر [سجل المراجع الموروث](../docs/VERIFIED_REFERENCES.md) و[سجل الأسبقية الحي](https://github.com/scientifica007/Primes_Study/blob/research/scientific-priority/priority/CANDIDATES.md)، مع مراعاة تصحيحات توثيق المصادر فيه.

## مراجعة المراجع بعد توفير المؤلف للنسخ
[ملحق GP-S01](reviews/GP-S01-reference-review-2026-11-28.md): فحص نصي لـ Gallo وآخرين (1993)، وGoguen–Meseguer (1992/1989)، وBergman–Slutzki (2002). توثيق اختزال القواعد إلى حواف منفصلة مع حفظ الإغلاق وفقدان معلومة الإنتاج المشروط بالحضور. لا ادعاء جدة أو فحص بصري جديد.

## GP-S02
[الدراسة](studies/GP-S02-reference-identity.md) و[التدقيق](results/gp-s02-audit.json): 4096 نظام قواعد، 5 تقسيمات، 8 مخزونات؛ ثبت عدم رتابة الأولية مع دمج الهوية وحدود التوليد في الصورة. ارتباط مباشر بشرط siphon البنيوي المعروف في شبكات Petri. لا ادعاء أسبقية.

## GP-S03
[الدراسة](studies/GP-S03-production-and-knowledge.md) و[التدقيق](results/gp-s03-audit.json): فصل الظهور في المجال عن السجل والمعرفة، شرط التعيين من المشاهدة، وقيد التكافؤ بين الشاهد الخارجي والظهور. سوابق في المنطق المعرفي وأفعال الاستشعار؛ لا ادعاء جدة.

## التالي
[GP-S01](studies/GP-S01-typed-generative-interactions.md) مكتملة في النموذج المعلن. التدقيق: 4352 نظامًا؛ اكتُشف وصُحح تعميم خاطئ على الفئات. GP-S02 مكتملة. GP-S03 مكتملة. التالي المقترح GP-S04: المدخلات الفعلية والخلفية وشروط الإمكان، أو السؤال الذي يختاره المؤلف. حدّث السجل بعد كل دراسة. لا تستنتج من التأسيس أن النتائج الموروثة خضعت لتحكيم مستقل أو أن التصنيف المقترح قد اعتمد.
