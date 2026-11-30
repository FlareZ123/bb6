import MultiBirthAffine

namespace Agent27.G16.MultiBirth.Event5

/-! The exact grouped upper input word following birth 3. The certificate
    proves an infinite prepared cylinder, not yet source-orbit reachability. -/

private theorem step0 : SymDrive (ASig.carry (⟨42, 0⟩ : Aff)) [(⟨13, 16777216⟩ : Aff), (⟨9, 8388608⟩ : Aff), (⟨6, 8388608⟩ : Aff)] [(⟨31, 8388608⟩ : Aff), (⟨37, 16777216⟩ : Aff), (⟨6, 8388608⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.odd (⟨13, 16777216⟩ : Aff) (⟨42, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨9, 8388608⟩ : Aff) (⟨28, 8388608⟩ : Aff)) (SymDrive.quiet (⟨6, 8388608⟩ : Aff)))

private theorem step1 : SymDrive (ASig.carry (⟨51, 0⟩ : Aff)) [(⟨31, 8388608⟩ : Aff), (⟨37, 16777216⟩ : Aff), (⟨6, 8388608⟩ : Aff)] [(⟨42, 4194304⟩ : Aff), (⟨42, 10485760⟩ : Aff), (⟨45, 18874368⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.even (⟨31, 8388608⟩ : Aff) (⟨51, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.odd (⟨37, 16777216⟩ : Aff) (⟨40, 4194304⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.add (⟨6, 8388608⟩ : Aff) (⟨39, 10485760⟩ : Aff)))

private theorem step2 : SymDrive (ASig.add (⟨57, 0⟩ : Aff)) [(⟨42, 4194304⟩ : Aff), (⟨42, 10485760⟩ : Aff), (⟨45, 18874368⟩ : Aff)] [(⟨99, 4194304⟩ : Aff), (⟨42, 10485760⟩ : Aff), (⟨45, 18874368⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.add (⟨42, 4194304⟩ : Aff) (⟨57, 0⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨42, 10485760⟩ : Aff)) (SymDrive.quiet (⟨45, 18874368⟩ : Aff)))

private theorem step3 : SymDrive (ASig.carry (⟨59, 0⟩ : Aff)) [(⟨99, 4194304⟩ : Aff), (⟨42, 10485760⟩ : Aff), (⟨45, 18874368⟩ : Aff)] [(⟨80, 2097152⟩ : Aff), (⟨61, 6291456⟩ : Aff), (⟨53, 12582912⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] (some (⟨104, 25165824⟩ : Aff)) :=
  SymDrive.cons (SymOrd.even (⟨99, 4194304⟩ : Aff) (⟨59, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.even (⟨42, 10485760⟩ : Aff) (⟨78, 2097152⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.top (⟨45, 18874368⟩ : Aff) (⟨59, 6291456⟩ : Aff) (⟨53, 12582912⟩ : Aff) 1 (by decide) (by decide) (by decide) (by decide)))

private theorem step4 : SymDrive (ASig.add (⟨61, 0⟩ : Aff)) [(⟨80, 2097152⟩ : Aff), (⟨61, 6291456⟩ : Aff), (⟨53, 12582912⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨141, 2097152⟩ : Aff), (⟨61, 6291456⟩ : Aff), (⟨53, 12582912⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.add (⟨80, 2097152⟩ : Aff) (⟨61, 0⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨61, 6291456⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨53, 12582912⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step5 : SymDrive (ASig.carry (⟨61, 0⟩ : Aff)) [(⟨141, 2097152⟩ : Aff), (⟨61, 6291456⟩ : Aff), (⟨53, 12582912⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨102, 1048576⟩ : Aff), (⟨84, 3670016⟩ : Aff), (⟨134, 16252928⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.even (⟨141, 2097152⟩ : Aff) (⟨61, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.odd (⟨61, 6291456⟩ : Aff) (⟨100, 1048576⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨53, 12582912⟩ : Aff) (⟨81, 3670016⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step6 : SymDrive (ASig.add (⟨125, 0⟩ : Aff)) [(⟨102, 1048576⟩ : Aff), (⟨84, 3670016⟩ : Aff), (⟨134, 16252928⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨227, 1048576⟩ : Aff), (⟨84, 3670016⟩ : Aff), (⟨134, 16252928⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.add (⟨102, 1048576⟩ : Aff) (⟨125, 0⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨84, 3670016⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨134, 16252928⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step7 : SymDrive (ASig.carry (⟨62, 0⟩ : Aff)) [(⟨227, 1048576⟩ : Aff), (⟨84, 3670016⟩ : Aff), (⟨134, 16252928⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨148, 524288⟩ : Aff), (⟨229, 4194304⟩ : Aff), (⟨134, 16252928⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.odd (⟨227, 1048576⟩ : Aff) (⟨62, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨84, 3670016⟩ : Aff) (⟨145, 524288⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨134, 16252928⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step8 : SymDrive (ASig.carry (⟨61, 0⟩ : Aff)) [(⟨148, 524288⟩ : Aff), (⟨229, 4194304⟩ : Aff), (⟨134, 16252928⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨108, 262144⟩ : Aff), (⟨334, 4456448⟩ : Aff), (⟨134, 16252928⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.odd (⟨148, 524288⟩ : Aff) (⟨61, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨229, 4194304⟩ : Aff) (⟨105, 262144⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨134, 16252928⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step9 : SymDrive (ASig.add (⟨125, 0⟩ : Aff)) [(⟨108, 262144⟩ : Aff), (⟨334, 4456448⟩ : Aff), (⟨134, 16252928⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨233, 262144⟩ : Aff), (⟨334, 4456448⟩ : Aff), (⟨134, 16252928⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.add (⟨108, 262144⟩ : Aff) (⟨125, 0⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨334, 4456448⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨134, 16252928⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step10 : SymDrive (ASig.carry (⟨62, 0⟩ : Aff)) [(⟨233, 262144⟩ : Aff), (⟨334, 4456448⟩ : Aff), (⟨134, 16252928⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨151, 131072⟩ : Aff), (⟨482, 4587520⟩ : Aff), (⟨134, 16252928⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.odd (⟨233, 262144⟩ : Aff) (⟨62, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨334, 4456448⟩ : Aff) (⟨148, 131072⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨134, 16252928⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step11 : SymDrive (ASig.carry (⟨61, 0⟩ : Aff)) [(⟨151, 131072⟩ : Aff), (⟨482, 4587520⟩ : Aff), (⟨134, 16252928⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨107, 65536⟩ : Aff), (⟨297, 2326528⟩ : Aff), (⟨428, 18579456⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.even (⟨151, 131072⟩ : Aff) (⟨61, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.odd (⟨482, 4587520⟩ : Aff) (⟨105, 65536⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨134, 16252928⟩ : Aff) (⟨294, 2326528⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step12 : SymDrive (ASig.add (⟨125, 0⟩ : Aff)) [(⟨107, 65536⟩ : Aff), (⟨297, 2326528⟩ : Aff), (⟨428, 18579456⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨232, 65536⟩ : Aff), (⟨297, 2326528⟩ : Aff), (⟨428, 18579456⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.add (⟨107, 65536⟩ : Aff) (⟨125, 0⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨297, 2326528⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨428, 18579456⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step13 : SymDrive (ASig.carry (⟨62, 0⟩ : Aff)) [(⟨232, 65536⟩ : Aff), (⟨297, 2326528⟩ : Aff), (⟨428, 18579456⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨148, 32768⟩ : Aff), (⟨225, 1179648⟩ : Aff), (⟨650, 19759104⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.even (⟨232, 65536⟩ : Aff) (⟨62, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.odd (⟨297, 2326528⟩ : Aff) (⟨146, 32768⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨428, 18579456⟩ : Aff) (⟨222, 1179648⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step14 : SymDrive (ASig.carry (⟨61, 0⟩ : Aff)) [(⟨148, 32768⟩ : Aff), (⟨225, 1179648⟩ : Aff), (⟨650, 19759104⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨108, 16384⟩ : Aff), (⟨330, 1196032⟩ : Aff), (⟨650, 19759104⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.odd (⟨148, 32768⟩ : Aff) (⟨61, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨225, 1179648⟩ : Aff) (⟨105, 16384⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨650, 19759104⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step15 : SymDrive (ASig.add (⟨125, 0⟩ : Aff)) [(⟨108, 16384⟩ : Aff), (⟨330, 1196032⟩ : Aff), (⟨650, 19759104⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨233, 16384⟩ : Aff), (⟨330, 1196032⟩ : Aff), (⟨650, 19759104⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.add (⟨108, 16384⟩ : Aff) (⟨125, 0⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨330, 1196032⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨650, 19759104⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step16 : SymDrive (ASig.carry (⟨62, 0⟩ : Aff)) [(⟨233, 16384⟩ : Aff), (⟨330, 1196032⟩ : Aff), (⟨650, 19759104⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨151, 8192⟩ : Aff), (⟨478, 1204224⟩ : Aff), (⟨650, 19759104⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.odd (⟨233, 16384⟩ : Aff) (⟨62, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨330, 1196032⟩ : Aff) (⟨148, 8192⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨650, 19759104⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step17 : SymDrive (ASig.carry (⟨61, 0⟩ : Aff)) [(⟨151, 8192⟩ : Aff), (⟨478, 1204224⟩ : Aff), (⟨650, 19759104⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨107, 4096⟩ : Aff), (⟨295, 604160⟩ : Aff), (⟨942, 20363264⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.even (⟨151, 8192⟩ : Aff) (⟨61, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.odd (⟨478, 1204224⟩ : Aff) (⟨105, 4096⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨650, 19759104⟩ : Aff) (⟨292, 604160⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step18 : SymDrive (ASig.add (⟨125, 0⟩ : Aff)) [(⟨107, 4096⟩ : Aff), (⟨295, 604160⟩ : Aff), (⟨942, 20363264⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨232, 4096⟩ : Aff), (⟨295, 604160⟩ : Aff), (⟨942, 20363264⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.add (⟨107, 4096⟩ : Aff) (⟨125, 0⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨295, 604160⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨942, 20363264⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step19 : SymDrive (ASig.carry (⟨62, 0⟩ : Aff)) [(⟨232, 4096⟩ : Aff), (⟨295, 604160⟩ : Aff), (⟨942, 20363264⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨148, 2048⟩ : Aff), (⟨224, 303104⟩ : Aff), (⟨1163, 20666368⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.even (⟨232, 4096⟩ : Aff) (⟨62, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.odd (⟨295, 604160⟩ : Aff) (⟨146, 2048⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨942, 20363264⟩ : Aff) (⟨221, 303104⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step20 : SymDrive (ASig.carry (⟨61, 0⟩ : Aff)) [(⟨148, 2048⟩ : Aff), (⟨224, 303104⟩ : Aff), (⟨1163, 20666368⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨108, 1024⟩ : Aff), (⟨329, 304128⟩ : Aff), (⟨1163, 20666368⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.odd (⟨148, 2048⟩ : Aff) (⟨61, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨224, 303104⟩ : Aff) (⟨105, 1024⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨1163, 20666368⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step21 : SymDrive (ASig.add (⟨125, 0⟩ : Aff)) [(⟨108, 1024⟩ : Aff), (⟨329, 304128⟩ : Aff), (⟨1163, 20666368⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨233, 1024⟩ : Aff), (⟨329, 304128⟩ : Aff), (⟨1163, 20666368⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.add (⟨108, 1024⟩ : Aff) (⟨125, 0⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨329, 304128⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨1163, 20666368⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step22 : SymDrive (ASig.carry (⟨62, 0⟩ : Aff)) [(⟨233, 1024⟩ : Aff), (⟨329, 304128⟩ : Aff), (⟨1163, 20666368⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨151, 512⟩ : Aff), (⟨477, 304640⟩ : Aff), (⟨1163, 20666368⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.odd (⟨233, 1024⟩ : Aff) (⟨62, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨329, 304128⟩ : Aff) (⟨148, 512⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨1163, 20666368⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨29, 6291456⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step23 : SymDrive (ASig.carry (⟨61, 0⟩ : Aff)) [(⟨151, 512⟩ : Aff), (⟨477, 304640⟩ : Aff), (⟨1163, 20666368⟩ : Aff), (⟨29, 6291456⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨107, 256⟩ : Aff), (⟨292, 152448⟩ : Aff), (⟨730, 10409408⟩ : Aff), (⟨756, 16700864⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.even (⟨151, 512⟩ : Aff) (⟨61, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.even (⟨477, 304640⟩ : Aff) (⟨105, 256⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.odd (⟨1163, 20666368⟩ : Aff) (⟨290, 152448⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨29, 6291456⟩ : Aff) (⟨727, 10409408⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step24 : SymDrive (ASig.add (⟨125, 0⟩ : Aff)) [(⟨107, 256⟩ : Aff), (⟨292, 152448⟩ : Aff), (⟨730, 10409408⟩ : Aff), (⟨756, 16700864⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨232, 256⟩ : Aff), (⟨292, 152448⟩ : Aff), (⟨730, 10409408⟩ : Aff), (⟨756, 16700864⟩ : Aff), (⟨26, 6291456⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.add (⟨107, 256⟩ : Aff) (⟨125, 0⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨292, 152448⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨730, 10409408⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨756, 16700864⟩ : Aff)) (SymDrive.quiet (⟨26, 6291456⟩ : Aff)))))

private theorem step25 : SymDrive (ASig.carry (⟨62, 0⟩ : Aff)) [(⟨232, 256⟩ : Aff), (⟨292, 152448⟩ : Aff), (⟨730, 10409408⟩ : Aff), (⟨756, 16700864⟩ : Aff), (⟨26, 6291456⟩ : Aff)] [(⟨148, 128⟩ : Aff), (⟨220, 76288⟩ : Aff), (⟨475, 5242848⟩ : Aff), (⟨618, 10971856⟩ : Aff), (⟨641, 17263312⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.even (⟨232, 256⟩ : Aff) (⟨62, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.even (⟨292, 152448⟩ : Aff) (⟨146, 128⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.even (⟨730, 10409408⟩ : Aff) (⟨218, 76288⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.odd (⟨756, 16700864⟩ : Aff) (⟨473, 5242848⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.add (⟨26, 6291456⟩ : Aff) (⟨615, 10971856⟩ : Aff)))))

private theorem step26 : SymDrive (ASig.carry (⟨61, 0⟩ : Aff)) [(⟨148, 128⟩ : Aff), (⟨220, 76288⟩ : Aff), (⟨475, 5242848⟩ : Aff), (⟨618, 10971856⟩ : Aff), (⟨641, 17263312⟩ : Aff)] [(⟨108, 64⟩ : Aff), (⟨325, 76352⟩ : Aff), (⟨475, 5242848⟩ : Aff), (⟨618, 10971856⟩ : Aff), (⟨641, 17263312⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.odd (⟨148, 128⟩ : Aff) (⟨61, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨220, 76288⟩ : Aff) (⟨105, 64⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨475, 5242848⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨618, 10971856⟩ : Aff)) (SymDrive.quiet (⟨641, 17263312⟩ : Aff)))))

private theorem step27 : SymDrive (ASig.add (⟨125, 0⟩ : Aff)) [(⟨108, 64⟩ : Aff), (⟨325, 76352⟩ : Aff), (⟨475, 5242848⟩ : Aff), (⟨618, 10971856⟩ : Aff), (⟨641, 17263312⟩ : Aff)] [(⟨233, 64⟩ : Aff), (⟨325, 76352⟩ : Aff), (⟨475, 5242848⟩ : Aff), (⟨618, 10971856⟩ : Aff), (⟨641, 17263312⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.add (⟨108, 64⟩ : Aff) (⟨125, 0⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨325, 76352⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨475, 5242848⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨618, 10971856⟩ : Aff)) (SymDrive.quiet (⟨641, 17263312⟩ : Aff)))))

private theorem step28 : SymDrive (ASig.carry (⟨62, 0⟩ : Aff)) [(⟨233, 64⟩ : Aff), (⟨325, 76352⟩ : Aff), (⟨475, 5242848⟩ : Aff), (⟨618, 10971856⟩ : Aff), (⟨641, 17263312⟩ : Aff)] [(⟨151, 32⟩ : Aff), (⟨473, 76384⟩ : Aff), (⟨475, 5242848⟩ : Aff), (⟨618, 10971856⟩ : Aff), (⟨641, 17263312⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.odd (⟨233, 64⟩ : Aff) (⟨62, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨325, 76352⟩ : Aff) (⟨148, 32⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨475, 5242848⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨618, 10971856⟩ : Aff)) (SymDrive.quiet (⟨641, 17263312⟩ : Aff)))))

private theorem step29 : SymDrive (ASig.carry (⟨61, 0⟩ : Aff)) [(⟨151, 32⟩ : Aff), (⟨473, 76384⟩ : Aff), (⟨475, 5242848⟩ : Aff), (⟨618, 10971856⟩ : Aff), (⟨641, 17263312⟩ : Aff)] [(⟨107, 16⟩ : Aff), (⟨290, 38200⟩ : Aff), (⟨385, 2640524⟩ : Aff), (⟨1000, 13612380⟩ : Aff), (⟨641, 17263312⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.even (⟨151, 32⟩ : Aff) (⟨61, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.even (⟨473, 76384⟩ : Aff) (⟨105, 16⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.odd (⟨475, 5242848⟩ : Aff) (⟨288, 38200⟩ : Aff) (by decide) (by decide) (by decide)) (SymDrive.cons (SymOrd.add (⟨618, 10971856⟩ : Aff) (⟨382, 2640524⟩ : Aff)) (SymDrive.quiet (⟨641, 17263312⟩ : Aff)))))

private theorem step30 : SymDrive (ASig.add (⟨125, 0⟩ : Aff)) [(⟨107, 16⟩ : Aff), (⟨290, 38200⟩ : Aff), (⟨385, 2640524⟩ : Aff), (⟨1000, 13612380⟩ : Aff), (⟨641, 17263312⟩ : Aff)] [(⟨232, 16⟩ : Aff), (⟨290, 38200⟩ : Aff), (⟨385, 2640524⟩ : Aff), (⟨1000, 13612380⟩ : Aff), (⟨641, 17263312⟩ : Aff)] none :=
  SymDrive.cons (SymOrd.add (⟨107, 16⟩ : Aff) (⟨125, 0⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨290, 38200⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨385, 2640524⟩ : Aff)) (SymDrive.cons (SymOrd.quiet (⟨1000, 13612380⟩ : Aff)) (SymDrive.quiet (⟨641, 17263312⟩ : Aff)))))

def initial : List Aff := [(⟨13, 16777216⟩ : Aff), (⟨9, 8388608⟩ : Aff), (⟨6, 8388608⟩ : Aff)]
def inputPrefix : List ASig := [(ASig.carry (⟨42, 0⟩ : Aff)), (ASig.carry (⟨51, 0⟩ : Aff)), (ASig.add (⟨57, 0⟩ : Aff)), (ASig.carry (⟨59, 0⟩ : Aff)), (ASig.add (⟨61, 0⟩ : Aff)), (ASig.carry (⟨61, 0⟩ : Aff)), (ASig.add (⟨125, 0⟩ : Aff)), (ASig.carry (⟨62, 0⟩ : Aff)), (ASig.carry (⟨61, 0⟩ : Aff)), (ASig.add (⟨125, 0⟩ : Aff)), (ASig.carry (⟨62, 0⟩ : Aff)), (ASig.carry (⟨61, 0⟩ : Aff)), (ASig.add (⟨125, 0⟩ : Aff)), (ASig.carry (⟨62, 0⟩ : Aff)), (ASig.carry (⟨61, 0⟩ : Aff)), (ASig.add (⟨125, 0⟩ : Aff)), (ASig.carry (⟨62, 0⟩ : Aff)), (ASig.carry (⟨61, 0⟩ : Aff)), (ASig.add (⟨125, 0⟩ : Aff)), (ASig.carry (⟨62, 0⟩ : Aff)), (ASig.carry (⟨61, 0⟩ : Aff)), (ASig.add (⟨125, 0⟩ : Aff)), (ASig.carry (⟨62, 0⟩ : Aff)), (ASig.carry (⟨61, 0⟩ : Aff)), (ASig.add (⟨125, 0⟩ : Aff)), (ASig.carry (⟨62, 0⟩ : Aff)), (ASig.carry (⟨61, 0⟩ : Aff)), (ASig.add (⟨125, 0⟩ : Aff)), (ASig.carry (⟨62, 0⟩ : Aff)), (ASig.carry (⟨61, 0⟩ : Aff)), (ASig.add (⟨125, 0⟩ : Aff))]
def finalStack : List Aff := [(⟨232, 16⟩ : Aff), (⟨290, 38200⟩ : Aff), (⟨385, 2640524⟩ : Aff), (⟨1000, 13612380⟩ : Aff), (⟨641, 17263312⟩ : Aff)]
def observations : List (Option Aff) := [none, none, none, some (⟨104, 25165824⟩ : Aff), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
def finalP : Aff := (⟨1290, 24734409⟩ : Aff)

theorem prefix_certificate : SymRun initial inputPrefix finalStack observations :=
  SymRun.cons step0 (SymRun.cons step1 (SymRun.cons step2 (SymRun.cons step3 (SymRun.cons step4 (SymRun.cons step5 (SymRun.cons step6 (SymRun.cons step7 (SymRun.cons step8 (SymRun.cons step9 (SymRun.cons step10 (SymRun.cons step11 (SymRun.cons step12 (SymRun.cons step13 (SymRun.cons step14 (SymRun.cons step15 (SymRun.cons step16 (SymRun.cons step17 (SymRun.cons step18 (SymRun.cons step19 (SymRun.cons step20 (SymRun.cons step21 (SymRun.cons step22 (SymRun.cons step23 (SymRun.cons step24 (SymRun.cons step25 (SymRun.cons step26 (SymRun.cons step27 (SymRun.cons step28 (SymRun.cons step29 (SymRun.cons step30 (SymRun.nil finalStack)))))))))))))))))))))))))))))))

theorem last_gate : SymGate (ASig.carry (⟨62, 0⟩ : Aff)) finalStack finalP :=
  SymGate.cons (SymOrd.even (⟨232, 16⟩ : Aff) (⟨62, 0⟩ : Aff) (by decide) (by decide) (by decide)) (SymGate.cons (SymOrd.even (⟨290, 38200⟩ : Aff) (⟨146, 8⟩ : Aff) (by decide) (by decide) (by decide)) (SymGate.cons (SymOrd.even (⟨385, 2640524⟩ : Aff) (⟨217, 19104⟩ : Aff) (by decide) (by decide) (by decide)) (SymGate.cons (SymOrd.even (⟨1000, 13612380⟩ : Aff) (⟨300, 1329814⟩ : Aff) (by decide) (by decide) (by decide)) (SymGate.top (⟨641, 17263312⟩ : Aff) (⟨649, 7471097⟩ : Aff)))))

theorem final_gate_sound (z : Nat) :
    (drive (Signal.carry 62) (driveWord (initial.map (fun a => a.eval z))
      (inputPrefix.map (fun e => e.eval z))).1).2 = some (1290 + 24734409 * z) := by
  rw [prefix_certificate.sound z]
  simpa [ASig.eval, Aff.eval, finalP] using last_gate.gate_sound z

theorem no_final_power (z j : Nat) : finalP.eval z+2 ≠ 2^j := by
  apply affine_no_power finalP 19 (by decide)
  intro n
  have h : 2^n % 19 ≠ 0 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      have hb : 2^n % 19 < 19 := Nat.mod_lt _ (by decide)
      omega
  exact h

theorem final_gate_exclusion_sound (z j : Nat) :
    ∃ P, (drive (Signal.carry 62) (driveWord (initial.map (fun a => a.eval z))
      (inputPrefix.map (fun e => e.eval z))).1).2 = some P ∧ P+2 ≠ 2^j := by
  refine ⟨finalP.eval z, ?_, no_final_power z j⟩
  simpa [finalP, Aff.eval] using final_gate_sound z

end Agent27.G16.MultiBirth.Event5

#print axioms Agent27.G16.MultiBirth.Event5.final_gate_sound
#print axioms Agent27.G16.MultiBirth.Event5.no_final_power

#print axioms Agent27.G16.MultiBirth.Event5.final_gate_exclusion_sound
