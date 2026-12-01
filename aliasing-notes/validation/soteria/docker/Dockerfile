FROM ubuntu:24.04
ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
    build-essential curl git ca-certificates opam unzip python3 python3-pip time \
    libgmp-dev pkg-config m4 bubblewrap rsync patch wget xz-utils zstd jq sudo \
    && rm -rf /var/lib/apt/lists/*
ARG UID=11679585
ARG GID=100
RUN (getent group $GID || groupadd -g $GID amazon) && useradd -m -u $UID -g $GID -s /bin/bash eval
USER eval
WORKDIR /home/eval
